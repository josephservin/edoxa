/- The model of EdoxaProofs/Ball.lean against the runtime: reads the lines of balls.edoxa, and computes each result again. -/
import EdoxaProofs.Ball
open Edoxa.Ball

def show' : Result Ball → String
  | .ok b => s!"{b.m} {b.r} {b.e}"
  | .error .tooFew => "bits"
  | .error .zeroDivisor => "zero"
  | .error .negative => "negative"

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
  | _ => none

def check1 (l : String) : Option Bool := do
  match l.splitOn " " with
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
    if l.endsWith "bits" || l.endsWith "zero" || l.endsWith "negative" then stops := stops + 1
    if check1 l != some true then
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"differs: {l}"
  IO.println s!"{n} results compared, {stops} of them stops, {bad} differ"
  return if bad = 0 && n > 0 then 0 else 1
