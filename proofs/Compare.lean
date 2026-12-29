/- The models of EdoxaProofs/Ball.lean, Loop.lean, Graph.lean, Exp.lean, Log.lean, Trig.lean, Arctan.lean, PrecisePi.lean and Gosper.lean against the runtime and the library: reads the lines of balls.edoxa,
loops.edoxa, slots.edoxa and exacts.edoxa, and computes each result again. -/
import EdoxaProofs.Graph
import EdoxaProofs.Log
import EdoxaProofs.PrecisePi
import EdoxaProofs.Gosper
open Edoxa.Ball

def show' : Result Ball → String
  | .ok b => s!"{b.m} {b.r} {b.e}"
  | .error .tooFew => "bits"
  | .error .zeroDivisor => "zero"
  | .error .negative => "negative"
  | .error .tooLarge => "large"

def again (op : String) (p : Int) (x y : Ball) : Option (Result Ball) :=
  match op with
  | "round" => some (round x p)
  | "add" => some (add x y p)
  | "sub" => some (sub x y p)
  | "mul" => some (mul x y p)
  | "div" => some (div x y p)
  | "min" => some (min x y p)
  | "max" => some (max x y p)
  | "sqrt" => some (sqrt x p)
  | "exp" => some (exp x p)
  | "log" => some (log x p)
  | "sin" => some (sin x p)
  | "cos" => some (cos x p)
  | "arctan" => some (arctan x p)
  | "pi" => some (precisePi p)
  | "pnear" => some (piNear y.e.toNat p)
  | "anear" => some (arctanNear x y.e.toNat p)
  | "spieces" => some ((·.1) <$> sinPieces x.m.toNat x.e.toNat y.e.toNat p (lit 0) (lit 1))
  | "cpieces" => some ((·.2) <$> sinPieces x.m.toNat x.e.toNat y.e.toNat p (lit 0) (lit 1))
  | "pieces" => some (expPieces x.m.toNat y.m x.e.toNat p.toNat (lit 1))
  | _ => none

/-- The computations of loops.edoxa. -/
def madeLimit (a s b m r e p : Int) (n : Nat) : Result Ball :=
  if a * n / 4 + s > p then .error .tooFew else .ok { m := m * n + 1, r := r.toNat, e := e - b * n / 4 }
def madeRun (g s m r e p : Int) : Result Ball :=
  if p < s then .error .tooFew
  else .ok { m := m * p * (2 ^ (g * p / 4).toNat : Nat), r := r.toNat, e := e - g * p / 4 }

/-- n * 2^f = a / b, without computing a fraction. -/
def equals (n f : Int) (a : Int) (b : Nat) : Bool :=
  if 0 ≤ f then n * (2 ^ f.toNat : Nat) * b == a else n * b == a * (2 ^ (-f).toNat : Nat)
def sameAnswer : Answer → List String → Option Bool
  | .between i, [a, b, c, d] => do
    some (equals i.lo i.f (← a.toInt?) (← b.toNat?) && equals i.hi i.f (← c.toInt?) (← d.toNat?))
  | .unknown, r => some (r == ["unknown"])
  | _, _ => some false

/-- slots.edoxa: the steps again; `asked` says whether there was a request for the node itself. -/
def sameSlots (n : Node) (asked : Bool) : List String → Option Bool
  | [] => some true
  | "k" :: p :: b :: rest => do sameSlots (n.keep (← p.toInt?) (lit (← b.toInt?))) asked rest
  | "?" :: p :: b :: rest => do
    let b ← b.toInt?
    if n.known (← p.toInt?) = (if b = 0 then none else some (lit b)) then sameSlots n asked rest else some false
  | "o" :: rest => sameSlots (n.empty false) true rest
  | "n" :: rest => sameSlots (n.empty (!asked)) asked rest
  | _ => none

/-- exacts.edoxa: a number written with the operation first, as a machine and its state. -/
structure Machine where
  σ : Type
  next : σ → Edoxa.Gosper.Step σ
  s : σ
open Edoxa.Gosper in
partial def machine : List String → Option (Machine × List String)
  | "pi" :: l => some (⟨Nat, piNext, 0⟩, l)
  | "q" :: n :: d :: l => some (⟨_, listNext, terms n.toInt! d.toNat!⟩, l)
  | "root" :: n :: d :: l =>
    let k := n.toNat! * d.toNat!
    let r := Nat.sqrt k
    if r * r = k then some (⟨_, listNext, terms r d.toNat!⟩, l) else some (⟨_, rootNext, .first k d.toNat!⟩, l)
  | op :: l =>
    let t := if op == "+" then addCube else if op == "-" then subCube else if op == "*" then mulCube else divCube
    match machine l with
    | none => none
    | some (x, l) =>
      match machine l with
      | none => none
      | some (y, l) => some (⟨_, combine x.next y.next, start t x.s y.s⟩, l)
  | [] => none
/-- In lowest terms. -/
def shown (f : Edoxa.Gosper.Fr) : String := let g : Int := Int.gcd f.n f.d; s!"{f.n / g} {f.d / g}"
def sameExact (l : List String) : Option Bool :=
  match machine l with
  | some (m, "enclose" :: k :: n :: rest) =>
    let z := match Edoxa.Gosper.enclose m.next m.s (2 ^ k.toNat!) n.toNat! with
      | none => "unknown"
      | some (lo, hi) => shown lo ++ " " ++ shown hi
    some (z == " ".intercalate rest)
  | some (m, "ball" :: p :: rest) => some (show' (Edoxa.Gosper.fromExact m.next m.s p.toNat!) == " ".intercalate rest)
  | _ => none

def check1 (l : String) : Option Bool := do
  match l.splitOn " " with
  | "slots" :: rest => sameSlots {} false rest
  | "exact" :: rest => sameExact rest
  | "limit" :: p :: a :: s :: b :: m :: r :: e :: rest =>
    let z := limit (madeLimit (← a.toInt?) (← s.toInt?) (← b.toInt?) (← m.toInt?) (← r.toInt?) (← e.toInt?)) (← p.toInt?)
    some (show' z == " ".intercalate rest)
  | "approx" :: g :: s :: w :: m :: r :: e :: n :: d :: rest =>
    let w ← w.toInt?
    let z := approx (madeRun (← g.toInt?) (← s.toInt?) (← m.toInt?) (← r.toInt?) (← e.toInt?))
      (if w = 0 then none else some w) { num := ← n.toNat?, den := ← d.toNat? }
    sameAnswer z rest
  | op :: p :: m :: r :: e :: n :: s :: f :: rest =>
    let x : Ball := { m := ← m.toInt?, r := ← r.toNat?, e := ← e.toInt? }
    let y : Ball := { m := ← n.toInt?, r := ← s.toNat?, e := ← f.toInt? }
    let z ← again op (← p.toInt?) x y
    some (show' z == " ".intercalate rest)
  | _ => none

def main : IO UInt32 := do
  let h ← IO.getStdin
  let mut n := 0
  let mut stops := 0
  let mut bad := 0
  repeat
    let l ← h.getLine
    if l.isEmpty then break
    let l := l.trimAsciiEnd.toString
    n := n + 1
    if l.endsWith "bits" || l.endsWith "zero" || l.endsWith "negative" || l.endsWith "large" then stops := stops + 1
    if check1 l != some true then
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"differs: {l}"
  IO.println s!"{n} results compared, {stops} of them stops, {bad} differ"
  return if bad = 0 && n > 0 then 0 else 1
