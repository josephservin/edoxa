/-
`exp` of `precise` for up to 244 bits (edoxac/runtime/quick256.h), and `exp` for all.

The steps are those of Quick.lean with 256 bits behind the point: x = k log 2 + t, t = i/32 + j/1024 + l/32768 + u with u < 2^-15, and e^u is a sum of
14 terms. The error at the end is 56 units. What does not depend on the number of bits is taken from Quick.lean.

* `tables32`, `tables1024`, `tables32768`, `tablesLog`, `tablesInverses`   each number of the tables is right: the kernel computes it again with `expLong`
* `high256_near`   the product of two numbers, too small by less than 7 units
* `part256_near`   e^t
* `middle256_near` e^x for the middle of a ball
* `exp_sound`      **if x is in the ball a, and `exp` of a gives a ball, then e^x is in it**
* `fits256`        nothing is longer than the 256 bits it has in the runtime

`check.sh` compares the tables with those of the runtime, and `Compare.lean` the balls.
-/
import EdoxaProofs.Quick
namespace Edoxa.Ball
open Lean.Grind
set_option exponentiation.threshold 400

/-! ### The model -/

/-- e^(i/32) 2^255 -/
def exps32 : List Nat := [
  0x8000000000000000000000000000000000000000000000000000000000000000,
  0x84102b00893f64c705e841d5d4064bd355280bc29223403589fef98bfb0c3076,
  0x88415abbe9a76bead8d00cf112e4d4a8dd14aabac3e1237c624bec06ef3fcf23,
  0x8c949b83a7066b449e8c66dd40755e14f3da3da8ea6c327404261d08f503d876,
  0x910b022db7ae67ce76b441c27035c6a13c5f864254ab82bebbb5b0f28118966c,
  0x95a5ac59b963ca809bb3e062cebec9a532a1762230f5450ed23a6bec9bcb9778,
  0x9a65c0b85ac1a96a7062465be33249a2847358538982478c230db4adf1746808,
  0x9f4c6f5508ee5d51bbdee0206028ab6babbb03b010a259ca23cf2474bcef8461,
  0xa45af1e1f40c333b3de1db4dd55f29a7621c438b25df15854c9f4678ad3105f5,
  0xa9928c067d67bb6516cc14c91b4fdb2763232c3e9bfa0a1137a84887f71cf53f,
  0xaef48bb022ffa9da89923298baa201e14ed9617806799385f10196afa117c185,
  0xb4824965fca1967ed7cc08291bd3a5985c9b53139de09776d965ecd563a9bd88,
  0xba3d289edf7b5311a3c5b2cd849202e2bc7d210f9a5c6dbedc36bb7839d43d41,
  0xc026981a3daa2e5d65cddb8c44a5ecea65aa4053e134740490ca9c65a9e20ce6,
  0xc640123bd8007ee126da076c298885f789bf106785527ef93b07618576b0c25c,
  0xcc8b1d6a58ee609b8c7b829a7450149754110fd9a996a9b9e6ff9d1aa95d0bfe,
  0xd3094c70f034de4b96ff7d5b6f99fcd8fb28f8b60985a3ace225fe4831b3f966,
  0xd9bc3ee407caf5176670eb831541ab5ff615c6cde704fea6e2a71844edf5bf0a,
  0xe0a5a1892b223221955289dd211002f5ba617fe1f3f4f54792a2a7afe4b48c89,
  0xe7c72ec23ac545bf66c74a26eccc4bb2583cd3bb6f678cca7f2f51cdcd31d2dd,
  0xef22aefc071e02e544bd8397b6d52de2ca170f74050387f0a14067fc2c2a932d,
  0xf6b9f9206e0a0fc3abd8e26ffed266455c03bf5836404c21d8960c5ce0372057,
  0xfe8ef30c17c644e961db684632cb912112708a7aad8263b1d2a0a1dd4749b4fd]
/-- e^(i/1024) 2^255 -/
def exps1024 : List Nat := [
  0x8000000000000000000000000000000000000000000000000000000000000000,
  0x80200400555aaaeef1c7367437493bd52a408ea8a2d3aa122c6f8635927372a0,
  0x80401002ab0008893ea0eadeb97a6479cdd724d10abf4e86a202d35f75d2909c,
  0x8060240901b040d4e744a71efe4d38660295b6a465854e0f9076afe48c205922,
  0x808040155aabbbe9451521693554f733de7806498676076f1eb90105d0372a42,
  0x80a06429b7b3420310cc773a8a236bc9005dce48bb3124d15a6653bd6675accc,
  0x80c090481b081ba06f2ac8f58cb02cd43e5babe1e72f240b617ada6e9d17e8cf,
  0x80e0c472876c31a505a8f6f454bcea2039440b0dc9fbf71c7345698738836f06,
  0x810100ab00222d861931c15e39b44e9937b1c91eed70fa4680ab44b0c0482614,
  0x812144f388ed997eb8e40caf5f58b8b4ea9841df787e1e24ebda4c443be9afc7,
  0x8141914e261300cbf6e18da0ea8ed3a5cfcda14e4ad9c50e935e8d782bc9060f,
  0x8161e5bcdc580ff1312da00178b1fca3f36f4285624fa0288e58f35c0621de9e,
  0x81824241b103b5046ca08d0e773b6516b2d88edc0ac8a0c5a747371f2c5d5be9,
  0x81a2a6dea9de4002c3f4070041291ccf4b98f7c5309dc8536f49f16965389168,
  0x81c31395cd31832cecee20bc7b91b34f74d18ad005336697363e1ae20702f6df,
  0x81e3886921c8f36bd5b08a0413400594bf59fe830ab1afbd2fe482082dbbfd58,
  0x8204055aaef1c8bd5c3259f4822735a2b790820fa313b765835210e45ec2eb5c,
  0x82248a6c7c7b1ea921eb3356ad10d664d41e3f1e201ac12c0935066fdb1d13b3,
  0x824517a092b614bd7db70ff8c03134220da8747a8b08e05fe55bd24fd6d47369,
  0x8265acf8fa75ef148dfa8233fc6b810dfa77488555f54621df1da265dd02df39,
  0x82864a77bd1036e16d0fbdc36f1fc743277b532d181af4d3c67acf4e12a99dec,
  0x82a6f01ee45cdb058a053b351b7f162bfd10c339730d2e1b777733abaee04add,
  0x82c79df07ab650ae27b74b8436b9b9efcb17a122724def7f611a20a827f8a0ac,
  0x82e853ee8af9b3fa044e73d0c80bb990ee149c783b4d5cb5070bad1e0fecfc67,
  0x8309121b2086e8a72b2cebaf4adbb70d42bd273346104e0a173a4446c8bf2dd3,
  0x8329d8784740bac8f3561b31e3f800e12d051cd5838c37bbc64a4de6f1070c4b,
  0x834aa7080b8cff862c5b78945ba79cffb1fbb0298f0e13deb05103c105136fed,
  0x836b7dcc7a54b5df7bdaa85c64edccbd0e041143ce2e513f394cf0911d28664e,
  0x838c5cc7a104277ded9945c8cf3484c23f64c60c30830a66a77c428f0ba1fc43,
  0x83ad43fb8d8b0989b84b3c941ac6253f7aed07ea2f3c452a4a153cb2aea6dd81,
  0x83ce336a4e5c9d8939112059924302f798c338871ea56221f92cd86ce4cf116e,
  0x83ef2b15f26fd24827bc71578bc8b40e6f7c685d95cc9009232759e70d371e0d]
/-- e^(i/32768) 2^255 -/
def exps32768 : List Nat := [
  0x8000000000000000000000000000000000000000000000000000000000000000,
  0x800100010000aaab000022222d82db6db7ab7ae5e74b4182933fb8b937cb590c,
  0x800200040005555aaaaeeef1c71e11e1ee1f3e65d273f61dc89b350e831f3676,
  0x800300090012001b00206686cce8925df8bd6dbf304ac2f7c428f1dfdb7ebab6,
  0x80040010002aab000088893e94b94c64c70554776a04550b3864ea3847055102,
  0x8005001900535625ac4b580bcafc86e03a35304657f8092acb621db841d84d51,
  0x80060024009001b0040cd4e674493966822c0411b240c6116b5df3363075f275,
  0x8007003100e4adcb08c1035beff6699f85f62ef79d914e6092c4fe7503067bbe,
  0x8008004001555aaabbbbe93efbf08f0a626f93134f38662fac9d738c6e3ef393,
  0x8009005101e6088b1ec18f77ba0effe30e663151c7fcc4934a663591363f2174,
  0x800a0064029ab7b0341602f3b7296a6839a84457e825549e6fcddaea6ebab59b,
  0x800b007903776865fe8d55b5f42d5e4183691626b7b0562b9c90409e5d11aa93,
  0x800c009004801b00819ba006f173ea462c680cd6c86c448f8803cc3d47fc5d9e,
  0x800d00a905b8cfdbc16501c4bc9753647245bc7034590b8f94804ce1f31fe261,
  0x800e00c40725875bc2cda3d30108e9e9cb7330920d7048ef044a278ea9b71a55,
  0x800f00e108ca41ec8b89b9ab1ba702ec46281a4a44b1b5fff0ee8031d1fe43b7,
  0x801001000aab0002222d830c31931c1558cd1f2e491740436d4fcae7974a623b,
  0x801101210ccbc2188e3d4dcb4a88308e7f48307513e515aeb7cabac3f9e335e6,
  0x801201440f3088b3d83d77c36ef146500e9995853aa7a00e841db512d5f4680e,
  0x8013016911dd546009c270e5ca003b92b739371d281f2eaf74e600c55c52f1c7,
  0x8014019014d625b12d80bd69d004dca43ea4b8f1085a6564bcf8c01f19095e72,
  0x801501b9181efd434f5cf81d69444ae009901151815977bbfda114c57c075c24,
  0x801601e41bbbdbba7c7bd4d52190be0c222b932844c94630c59b32aa863a36e7,
  0x801702111fb0c1c2c35222fc5ce1a9db78f3c85428bbb51524fe34ac5a318cdf,
  0x801802402401b01033b4d045912c51d632810b2e10bfb144e5872823d898b3eb,
  0x8019027128b2a75edee8eb7a85bcd668e9ce87c2d665913f502ad83d7cddddf9,
  0x801a02a42dc7a872d7b3a76c984fc65be4723214e41ac1a65dcf48b80fde1b4d,
  0x801b02d93344b418326a5e05082c40734d415082af618626990d11851bc485b1,
  0x801c0310392dcb2305029375477eb179a1df7a3e0bc75345839b69a85dc88515,
  0x801d03493f86ee6f6721f98753343b7598b85b93cea6e66affb441551ea8c2bc,
  0x801e038446541ee1722e730e1196d34cdee7369bd0c48fa5d2fe178b31bcc235,
  0x801f03c14d995d65415e1775b7ea22952891f0c76e35b038f6bd52e9e8a254f0]
/-- 2^256 / q!, from q = 2 on -/
def inverses256 : List Nat := [
  0x8000000000000000000000000000000000000000000000000000000000000000,
  0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0x0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0x0222222222222222222222222222222222222222222222222222222222222222,
  0x005b05b05b05b05b05b05b05b05b05b05b05b05b05b05b05b05b05b05b05b05b,
  0x000d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d,
  0x0001a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01,
  0x00002e3bc74aad8e671f5583911ca002e3bc74aad8e671f5583911ca002e3bc7,
  0x0000049f93edde27d71cbbc05b4fa999e392d8777c170b65559f4e943337d2c7,
  0x0000006b99159fd5138e3f9d1f92e0df71c7880adcbc46daaab1643c04a7fbe3,
  0x00000008f76c77fc6c4bdaa26d4c3d67f425f600e7ba5b3ce38ec85a55b8aa52,
  0x00000000b092309d43684be51c198e91d7b4269d9babdfa238e3994206980d1a,
  0x000000000c9cba54603e4e905d6f8a2efd1f2754668c46d4baebaf84b75400ef]
/-- log 2 * 2^320 -/
def logTwo320 : Nat := 0xb17217f7d1cf79abc9e3b39803f2f6af40f343267298b62d8a0d175b8baafa2be7b876206debac98

/-- a b / 2^256 from the limbs of a and b, without the products that count for less than a unit. -/
def high256 (a b : Nat) : Nat :=
  let a0 := a % 2 ^ 64; let a1 := a / 2 ^ 64 % 2 ^ 64; let a2 := a / 2 ^ 128 % 2 ^ 64; let a3 := a / 2 ^ 192
  let b0 := b % 2 ^ 64; let b1 := b / 2 ^ 64 % 2 ^ 64; let b2 := b / 2 ^ 128 % 2 ^ 64; let b3 := b / 2 ^ 192
  a3 * b3 * 2 ^ 128 + (a3 * b2 + a2 * b3) * 2 ^ 64 + (a3 * b1 + a2 * b2 + a1 * b3) +
    (a3 * b0 / 2 ^ 64 + a2 * b1 / 2 ^ 64 + a1 * b2 / 2 ^ 64 + a0 * b3 / 2 ^ 64)

/-- 1/q! + u/(q+1)! + ... + u^(14-q)/14!, for the numbers 1/q!, ..., 1/14!. -/
def horner256 (u : Nat) : List Nat → Nat
  | [] => 0
  | [f] => f
  | f :: fs => f + high256 (horner256 u fs) u

/-- e^t 2^254 for t = T / 2^256. -/
def expPart256 (T : Nat) : Nat :=
  let u := T % 2 ^ 241
  let g := u + high256 (high256 u u) (horner256 u inverses256)
  let e := high256 (high256 (exps32.getD (T / 2 ^ 251) 0) (exps1024.getD (T / 2 ^ 246 % 32) 0)) (exps32768.getD (T / 2 ^ 241 % 32) 0)
  2 * (e + high256 e g)

/-- The rest t and the exponent k of the number V / 2^256, or of its negative. -/
def reduced256 (V : Nat) (neg : Bool) : Option (Nat × Int) :=
  let k := V / 2 ^ 216 * 0xb8aa3b295c17f0bb / 2 ^ 103
  let H := k * logTwo320 / 2 ^ 64
  if H ≤ V ∧ V - H < 2 ^ 256 then
    if neg then if V - H ≤ logTwo320 / 2 ^ 64 then some (logTwo320 / 2 ^ 64 - (V - H), -(k : Int) - 1) else none
    else some (V - H, k)
  else none

/-- e^x for the middle of the ball, if it is for this. -/
def middle256 (x : Ball) (p : Int) : Option Ball :=
  if 4 ≤ p ∧ p ≤ 244 ∧ x.m ≠ 0 ∧ len x.m.natAbs ≤ 256 ∧ -2 ^ 40 ≤ x.e ∧ x.e ≤ 20 ∧ len x.m.natAbs + x.e ≤ 20 then
    match reduced256 (shift x.m.natAbs (x.e + 256)) (x.m < 0) with
    | some (t, k) => if t < 23 * 2 ^ 251 then some { m := expPart256 t, r := 56, e := k - 254 } else none
    | none => none
  else none

/-- With 128 bits, or else with 256. -/
def anyMiddle (x : Ball) (p : Int) : Option Ball := match quickMiddle x p with
  | some z => some z
  | none => middle256 x p

/-- `exp`. -/
def exp (x : Ball) (p : Int) : Result Ball :=
  match anyMiddle x p with
  | some z => if 0 < len x.r + x.e then .error .tooFew else do
    let z ← round z (p + 8)
    let c ← expRest x p
    mul z c p
  | none => expLong x p

/-! ### The tables -/

theorem tables32 : ∀ i : Nat, i < 23 →
    inside (expLong { m := (i : Int), r := 0, e := -5 } 290) (exps32.getD i 0) (exps32.getD i 0 + 1) 255 = true := by decide +kernel
theorem tables1024 : ∀ j : Nat, j < 32 →
    inside (expLong { m := (j : Int), r := 0, e := -10 } 290) (exps1024.getD j 0) (exps1024.getD j 0 + 1) 255 = true := by decide +kernel
theorem tables32768 : ∀ j : Nat, j < 32 →
    inside (expLong { m := (j : Int), r := 0, e := -15 } 290) (exps32768.getD j 0) (exps32768.getD j 0 + 1) 255 = true := by decide +kernel
/-- e^L for the number L in the table is 2, but for 2^-278. -/
theorem tablesLog : inside (expLong { m := (logTwo320 : Int), r := 0, e := -320 } 310) (2 ^ 279 - 1) (2 ^ 279 + 1) 278 = true := by decide +kernel
theorem tablesInverses : ∀ q : Nat, q < 13 → inverses256.getD q 0 * fact (q + 2) ≤ 2 ^ 256 ∧
    2 ^ 256 ≤ (inverses256.getD q 0 + 1) * fact (q + 2) := by decide +kernel
theorem sizes256 : (∀ i : Nat, i < 23 → exps32.getD i 0 ≤ 2 ^ 256) ∧ (∀ j : Nat, j < 32 → exps1024.getD j 0 * 20 ≤ 11 * 2 ^ 256) ∧
    (∀ j : Nat, j < 32 → exps32768.getD j 0 * 100 ≤ 51 * 2 ^ 256) := by decide +kernel

/-! ### Products of the upper halves -/

theorem limbs_of (A : Nat) : A = A / 2 ^ 192 * 2 ^ 192 + A / 2 ^ 128 % 2 ^ 64 * 2 ^ 128 + A / 2 ^ 64 % 2 ^ 64 * 2 ^ 64 + A % 2 ^ 64 := by omega

theorem high256_nat (A B : Nat) : high256 A B * 2 ^ 256 ≤ A * B ∧ A * B < (high256 A B + 7) * 2 ^ 256 := by
  unfold high256
  dsimp only
  have ha := limbs_of A
  have hb := limbs_of B
  have la0 := Nat.mod_lt A (Nat.two_pow_pos 64)
  have la1 := Nat.mod_lt (A / 2 ^ 64) (Nat.two_pow_pos 64)
  have la2 := Nat.mod_lt (A / 2 ^ 128) (Nat.two_pow_pos 64)
  have lb0 := Nat.mod_lt B (Nat.two_pow_pos 64)
  have lb1 := Nat.mod_lt (B / 2 ^ 64) (Nat.two_pow_pos 64)
  have lb2 := Nat.mod_lt (B / 2 ^ 128) (Nat.two_pow_pos 64)
  generalize A / 2 ^ 192 = a3 at *
  generalize A / 2 ^ 128 % 2 ^ 64 = a2 at *
  generalize A / 2 ^ 64 % 2 ^ 64 = a1 at *
  generalize A % 2 ^ 64 = a0 at *
  generalize B / 2 ^ 192 = b3 at *
  generalize B / 2 ^ 128 % 2 ^ 64 = b2 at *
  generalize B / 2 ^ 64 % 2 ^ 64 = b1 at *
  generalize B % 2 ^ 64 = b0 at *
  have small : ∀ x y : Nat, x < 2 ^ 64 → y < 2 ^ 64 → x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := fun x y l m => Nat.mul_le_mul (by omega) (by omega)
  have l00 := small _ _ la0 lb0
  have l01 := small _ _ la0 lb1
  have l10 := small _ _ la1 lb0
  have l02 := small _ _ la0 lb2
  have l11 := small _ _ la1 lb1
  have l20 := small _ _ la2 lb0
  have e : A * B = a3 * b3 * 2 ^ 384 + (a3 * b2 + a2 * b3) * 2 ^ 320 + (a3 * b1 + a2 * b2 + a1 * b3) * 2 ^ 256 +
      (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3) * 2 ^ 192 + (a2 * b0 + a1 * b1 + a0 * b2) * 2 ^ 128 + (a1 * b0 + a0 * b1) * 2 ^ 64 + a0 * b0 := by
    rw [ha, hb]; grind
  rw [e]
  clear e ha hb small la0 la1 la2 lb0 lb1 lb2
  generalize a3 * b3 = p33 at *
  generalize a3 * b2 = p32 at *
  generalize a2 * b3 = p23 at *
  generalize a3 * b1 = p31 at *
  generalize a2 * b2 = p22 at *
  generalize a1 * b3 = p13 at *
  generalize a3 * b0 = p30 at *
  generalize a2 * b1 = p21 at *
  generalize a1 * b2 = p12 at *
  generalize a0 * b3 = p03 at *
  generalize a2 * b0 = p20 at *
  generalize a1 * b1 = p11 at *
  generalize a0 * b2 = p02 at *
  generalize a1 * b0 = p10 at *
  generalize a0 * b1 = p01 at *
  generalize a0 * b0 = p00 at *
  omega

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

theorem high256_near {h : K} (u : Unit 256 h) (A B : Nat) :
    val h A * val h B - 7 * h ≤ val h (high256 A B) ∧ val h (high256 A B) ≤ val h A * val h B := by
  have := prod_near u (high256_nat A B).1 (high256_nat A B).2
  rwa [show (((7 : Nat) : Int) : K) = 7 from Ring.intCast_ofNat 7] at this

/-! ### The series -/

theorem horner256_near {h : K} (u : Unit 256 h) (U : Nat) (x1 : val h U ≤ 1 / 32768) (l : List Nat) :
    ∀ q, l ≠ [] → (∀ i, i < l.length → l.getD i 0 * fact (q + i) ≤ 2 ^ 256 ∧ 2 ^ 256 ≤ (l.getD i 0 + 1) * fact (q + i)) →
      -(9 * h) ≤ val h (horner256 U l) - tail (val h U) q (l.length - 1) ∧ val h (horner256 U l) - tail (val h U) q (l.length - 1) ≤ 9 * h := by
  have first := fun F q => inv_near u (F := F) (q := q)
  have x0 := val_nonneg u U
  have hp := u.pos
  induction l with
  | nil => intro q c; exact absurd rfl c
  | cons F fs ih =>
    intro q _ t
    have t0 := t 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero] at t0
    have f := first F q t0.1 t0.2
    cases fs with
    | nil => simp only [horner256, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, tail]; constructor <;> grind
    | cons G gs =>
      have r := ih (q + 1) (by simp) (fun i hi => by
        have := t (i + 1) (by simp only [List.length_cons] at *; omega)
        rw [List.getD_cons_succ] at this
        rwa [show q + 1 + i = q + (i + 1) by omega])
      have hn := high256_near u (horner256 U (G :: gs)) U
      simp only [horner256, List.length_cons, Nat.add_sub_cancel] at r hn ⊢
      rw [val_add, show tail (val h U) q (gs.length + 1) = 1 / ((fact q : Int) : K) + val h U * tail (val h U) (q + 1) gs.length from rfl]
      generalize tail (val h U) (q + 1) gs.length = y at *
      generalize val h U = x at *
      generalize horner256 U (G :: gs) = A at *
      have m1 := OrderedRing.mul_le_mul_of_nonneg_right r.1 x0
      have m2 := OrderedRing.mul_le_mul_of_nonneg_right r.2 x0
      have m3 := OrderedRing.mul_le_mul_of_nonneg_left x1 (Std.le_of_lt hp)
      generalize 1 / ((fact q : Int) : K) = c at *
      constructor <;> grind

/-- e^x is 1 + x + x^2 (1/2! + ... + x^12/14!), but for 2^-256. -/
theorem series256 {e : K → K} (he : IsExp e) {h : K} (u : Unit 256 h) {x : K} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 32768) :
    -h ≤ e x - (1 + (x + x * x * tail x 2 12)) ∧ e x - (1 + (x + x * x * tail x 2 12)) ≤ h := by
  have p := prod_fact x 15
  have q := pow_le x0 x1 15
  rw [← p] at q
  have f : ((fact 15 : Int) : K) = 1307674368000 := by
    rw [show fact 15 = 1307674368000 by decide]; exact Ring.intCast_ofNat 1307674368000
  rw [f] at q
  have o := u.one
  have s := series_near he (x := x) (n := 15) (t := h / 2) (by grind) (by grind) (by omega) (by grind) (by grind)
  -- the last of the 15 terms counts for nothing either
  have last : sum (fun j => x / ((j : Int) : K)) 0 15 = sum (fun j => x / ((j : Int) : K)) 0 14 + prod (fun j => x / ((j : Int) : K)) 0 15 := by
    rw [show (15 : Nat) = 14 + 1 by rfl, sum_add]
    simp only [sum, prod]
    grind
  rw [last] at s
  have o1 : (((0 + 0 + 1 : Nat) : Int) : K) = 1 := Ring.intCast_one
  have o2 : (((0 + 1 + 1 : Nat) : Int) : K) = 2 := Ring.intCast_ofNat 2
  have p2 : prod (fun j => x / ((j : Int) : K)) 0 2 = x * x / 2 := by simp only [prod]; rw [o1, o2]; grind
  have s2 : sum (fun j => x / ((j : Int) : K)) 0 2 = x + x * x / 2 := by simp only [sum, prod]; rw [o1, o2]; grind
  rw [show (14 : Nat) = 2 + 12 by rfl, sum_add, p2, s2, Nat.zero_add] at s
  rw [tail_sum, show ((fact 2 : Int) : K) = 2 from Ring.intCast_ofNat 2]
  generalize sum (fun j => x / ((j : Int) : K)) 2 12 = z at *
  generalize prod (fun j => x / ((j : Int) : K)) 0 15 = w at *
  constructor <;> grind

/-! ### e^t -/

/-- A number A of a table: y 2^255, cut off -/
theorem table_near {h : K} (u : Unit 256 h) {A : Nat} {y : K} (a : ((A : Int) : K) ≤ y * 2 ^ 255) (b : y * 2 ^ 255 ≤ (((A + 1 : Nat) : Int) : K)) :
    2 * val h A ≤ y ∧ y ≤ 2 * val h A + 2 * h := by
  have o := u.one
  have hh : (2 : K) ^ 255 * h = 1 / 2 := by grind
  have p := Std.le_of_lt u.pos
  have a1 := OrderedRing.mul_le_mul_of_nonneg_right a p
  have a2 := OrderedRing.mul_le_mul_of_nonneg_right b p
  rw [show ((A + 1 : Nat) : Int) = (A : Int) + 1 by rfl, Ring.intCast_add, Ring.intCast_one, Semiring.mul_assoc, hh] at a2
  rw [Semiring.mul_assoc, hh] at a1
  unfold val; constructor <;> grind

theorem part256_near {e : K → K} (he : IsExp e) {h : K} (u : Unit 256 h) {T : Nat} (ht : T < 23 * 2 ^ 251) :
    -(194 * h) ≤ 4 * val h (expPart256 T) - e (val h T) ∧ 4 * val h (expPart256 T) - e (val h T) ≤ 194 * h ∧ 0 ≤ e (val h T) ∧ e (val h T) ≤ 5 / 2 := by
  have o := u.one
  have hp := u.pos
  have hs := u.small
  have i1 : T / 2 ^ 251 < 23 := by omega
  have j1 : T / 2 ^ 246 % 32 < 32 := by omega
  have l1 : T / 2 ^ 241 % 32 < 32 := by omega
  have ts : T = T / 2 ^ 251 * 2 ^ 251 + T / 2 ^ 246 % 32 * 2 ^ 246 + T / 2 ^ 241 % 32 * 2 ^ 241 + T % 2 ^ 241 := by omega
  have u1 : T % 2 ^ 241 ≤ 2 ^ 241 := by omega
  have a := inside_exp he (by omega) (tables32 _ i1)
  have b := inside_exp he (by omega) (tables1024 _ j1)
  have c := inside_exp he (by omega) (tables32768 _ l1)
  have a1 := table_near u a.1 a.2
  have b1 := table_near u b.1 b.2
  have c1 := table_near u c.1 c.2
  have sa := val_mono u (sizes256.1 _ i1)
  have sb := val_mono u (sizes256.2.1 _ j1)
  have sc := val_mono u (sizes256.2.2 _ l1)
  have vt : val h T = ((T / 2 ^ 251 : Nat) : Int) * (2 : K) ^ (-5 : Int) + ((T / 2 ^ 246 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int) +
      ((T / 2 ^ 241 % 32 : Nat) : Int) * (2 : K) ^ (-15 : Int) + val h (T % 2 ^ 241) := by
    have c5 : (2 : K) ^ (-5 : Int) = 2 ^ 251 * h := by rw [show (-5 : Int) = -(5 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    have c10 : (2 : K) ^ (-10 : Int) = 2 ^ 246 * h := by rw [show (-10 : Int) = -(10 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    have c15 : (2 : K) ^ (-15 : Int) = 2 ^ 241 * h := by rw [show (-15 : Int) = -(15 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    rw [c5, c10, c15]
    conv => lhs; rw [ts]
    rw [val_add, val_add, val_add, val_mul, val_mul, val_mul, cast_nat_pow, cast_nat_pow, cast_nat_pow]
    unfold val; grind
  have x0 := val_nonneg u (T % 2 ^ 241)
  have x1 := val_mono u u1
  have x1 : val h (T % 2 ^ 241) ≤ 1 / 32768 := by
    unfold val at x1 ⊢; rw [cast_nat_pow] at x1; grind
  rw [vt, he.add, he.add, he.add]
  have ser := series256 he u x0 x1
  have hor := horner256_near u (T % 2 ^ 241) x1 inverses256 2 (by decide) (fun i hi => by
    rw [Nat.add_comm 2 i]; exact tablesInverses i hi)
  rw [show inverses256.length - 1 = 12 by rfl] at hor
  have tl := tail_le x0 (show val h (T % 2 ^ 241) ≤ 1 / 1024 by grind) 12 2
  have half : tail (val h (T % 2 ^ 241)) 2 12 ≤ 1 := by
    have := tail_le x0 (show val h (T % 2 ^ 241) ≤ 1 / 1024 by grind) 11 3
    have m := OrderedRing.mul_le_mul_of_nonneg_left this.2 x0
    rw [show tail (val h (T % 2 ^ 241)) 2 12 = 1 / ((fact 2 : Int) : K) + val h (T % 2 ^ 241) * tail (val h (T % 2 ^ 241)) 3 11 from rfl,
      show ((fact 2 : Int) : K) = 2 from Ring.intCast_ofNat 2]
    grind
  unfold expPart256
  dsimp only
  clear a b c vt ts
  generalize e (((T / 2 ^ 251 : Nat) : Int) * (2 : K) ^ (-5 : Int)) = e1 at *
  generalize e (((T / 2 ^ 246 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int)) = e2 at *
  generalize e (((T / 2 ^ 241 % 32 : Nat) : Int) * (2 : K) ^ (-15 : Int)) = e3 at *
  generalize exps32.getD (T / 2 ^ 251) 0 = A at *
  generalize exps1024.getD (T / 2 ^ 246 % 32) 0 = B at *
  generalize exps32768.getD (T / 2 ^ 241 % 32) 0 = C at *
  clear ht i1 j1 l1 u1
  generalize T % 2 ^ 241 = U at *
  generalize horner256 U inverses256 = H at *
  have n1 := high256_near u U U
  have n2 := high256_near u (high256 U U) H
  have n3 := high256_near u A B
  have n5 := high256_near u (high256 A B) C
  generalize high256 U U = S at *
  generalize high256 S H = W at *
  generalize high256 A B = D at *
  generalize high256 D C = E at *
  have n4 := high256_near u E (U + W)
  generalize high256 E (U + W) = Q at *
  rw [Nat.mul_comm 2, val_mul, val_add, show (((2 : Nat) : Int) : K) = 2 from Ring.intCast_ofNat 2]
  rw [val_add] at n4
  have E0 := val_nonneg u E
  have D0 := val_nonneg u D
  have S0 := val_nonneg u S
  have H0 := val_nonneg u H
  have A0 := val_nonneg u A
  have B0 := val_nonneg u B
  have C0 := val_nonneg u C
  have sa : val h A ≤ 1 := by rwa [val_all u] at sa
  have sb : val h B ≤ 11 / 20 := by
    rw [val_mul, Nat.mul_comm 11, val_mul, val_all u, show (((20 : Nat) : Int) : K) = 20 from Ring.intCast_ofNat 20,
      show (((11 : Nat) : Int) : K) = 11 from Ring.intCast_ofNat 11] at sb
    grind
  have sc : val h C ≤ 51 / 100 := by
    rw [val_mul, Nat.mul_comm 51, val_mul, val_all u, show (((100 : Nat) : Int) : K) = 100 from Ring.intCast_ofNat 100,
      show (((51 : Nat) : Int) : K) = 51 from Ring.intCast_ofNat 51] at sc
    grind
  generalize val h U = x at *
  generalize val h S = s at *
  generalize val h H = y at *
  generalize val h W = w at *
  generalize val h A = α at *
  generalize val h B = β at *
  generalize val h C = γ at *
  generalize val h D = δ at *
  generalize val h E = ε at *
  generalize val h Q = q at *
  generalize tail x 2 12 = z at *
  generalize e x = ex at *
  have hh := OrderedRing.mul_le_mul_of_nonneg_left hs (Std.le_of_lt hp)
  have hh0 := OrderedRing.mul_nonneg (Std.le_of_lt hp) (Std.le_of_lt hp)
  clear o
  -- g
  have g1 : -(15 * h) ≤ w - x * x * z ∧ w - x * x * z ≤ h := by
    have xx := OrderedRing.mul_le_mul_of_nonneg_left x1 x0
    have m1 := OrderedRing.mul_le_mul_of_nonneg_right n1.1 H0
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right n1.2 H0
    have x2 : 0 ≤ x * x := OrderedRing.mul_nonneg x0 x0
    have m3 := OrderedRing.mul_le_mul_of_nonneg_left hor.1 x2
    have m4 := OrderedRing.mul_le_mul_of_nonneg_left hor.2 x2
    have m5 := OrderedRing.mul_le_mul_of_nonneg_right (show x * x ≤ 1 / 1048576 by grind) (Std.le_of_lt hp)
    have m6 := OrderedRing.mul_le_mul_of_nonneg_left (show y ≤ 1 + 9 * h by grind) (Std.le_of_lt hp)
    clear ser n3 n4 n5 a1 b1 c1 sa sb sc
    constructor <;> grind
  have g2 : 0 ≤ x * x * z ∧ x * x * z ≤ 1 / 32768 := by
    have xx := OrderedRing.mul_le_mul_of_nonneg_left x1 x0
    have x2 : 0 ≤ x * x := OrderedRing.mul_nonneg x0 x0
    have m3 := OrderedRing.mul_le_mul_of_nonneg_left half x2
    have m4 := OrderedRing.mul_nonneg x2 tl.1
    constructor <;> grind
  generalize x * x * z = r at *
  clear hor tl half n1 n2 S0 H0
  -- the product of the first two tables
  have p1 : -(35 * h) ≤ 4 * δ - e1 * e2 ∧ 4 * δ - e1 * e2 ≤ 0 ∧ 0 ≤ e1 * e2 ∧ e1 * e2 ≤ 23 / 10 := by
    have e10 : 0 ≤ e1 := by grind
    have e20 : 0 ≤ e2 := by grind
    have m1 := OrderedRing.mul_le_mul_of_nonneg_left b1.1 (show 0 ≤ 2 * α by grind)
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right a1.1 e20
    have m3 := OrderedRing.mul_le_mul_of_nonneg_right a1.2 e20
    have m4 := OrderedRing.mul_le_mul_of_nonneg_left b1.2 (show 0 ≤ 2 * α + 2 * h by grind)
    have m5 := OrderedRing.mul_le_mul_of_nonneg_right sa (Std.le_of_lt hp)
    have m6 := OrderedRing.mul_le_mul_of_nonneg_right sb (Std.le_of_lt hp)
    have m8 := OrderedRing.mul_le_mul_of_nonneg_left sb A0
    have m9 := OrderedRing.mul_nonneg e10 e20
    clear ser n4 n5 c1 sc g1 g2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  generalize e1 * e2 = P at *
  clear a1 b1 sa sb n3 A0 B0
  -- and of all three
  have p2 : -(98 * h) ≤ 8 * ε - P * e3 ∧ 8 * ε - P * e3 ≤ 0 ∧ 0 ≤ P * e3 ∧ P * e3 ≤ 12 / 5 := by
    have e30 : 0 ≤ e3 := by grind
    have m1 := OrderedRing.mul_le_mul_of_nonneg_left c1.1 (show 0 ≤ 4 * δ by grind)
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right (show 4 * δ ≤ P by grind) e30
    have m3 := OrderedRing.mul_le_mul_of_nonneg_left c1.2 p1.2.2.1
    have m4 := OrderedRing.mul_le_mul_of_nonneg_right (show P ≤ 4 * δ + 35 * h by grind) C0
    have m5 := OrderedRing.mul_le_mul_of_nonneg_right p1.2.2.2 (Std.le_of_lt hp)
    have m6 := OrderedRing.mul_le_mul_of_nonneg_right sc (Std.le_of_lt hp)
    have m7 := OrderedRing.mul_le_mul_of_nonneg_left sc p1.2.2.1
    have m9 := OrderedRing.mul_nonneg p1.2.2.1 e30
    clear ser n4 g1 g2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  generalize P * e3 = R at *
  clear c1 sc n5 C0 p1 D0
  -- all together
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left (show x + w ≤ x + r + h by grind) E0
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left (show x + r - 15 * h ≤ x + w by grind) E0
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right (show 8 * ε ≤ R by grind) (show 0 ≤ x + r by grind)
  have m4 := OrderedRing.mul_le_mul_of_nonneg_right (show R - 98 * h ≤ 8 * ε by grind) (show 0 ≤ x + r by grind)
  have m5 := OrderedRing.mul_le_mul_of_nonneg_right (show 8 * ε ≤ 12 / 5 by grind) (Std.le_of_lt hp)
  have m6 := OrderedRing.mul_le_mul_of_nonneg_left (show x + r ≤ 1 / 16384 by grind) (Std.le_of_lt hp)
  have m7 := OrderedRing.mul_le_mul_of_nonneg_left (show ex ≤ 1 + (x + r) + h by grind) p2.2.2.1
  have m8 := OrderedRing.mul_le_mul_of_nonneg_left (show 1 + (x + r) - h ≤ ex by grind) p2.2.2.1
  have m9 := OrderedRing.mul_le_mul_of_nonneg_right p2.2.2.2 (Std.le_of_lt hp)
  have m10 := OrderedRing.mul_le_mul_of_nonneg_left (show x + r ≤ 1 / 16384 by grind) p2.2.2.1
  have m11 := OrderedRing.mul_nonneg p2.2.2.1 (show 0 ≤ ex by grind)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ### The reduction by log 2 -/

/-- log 2, as in the table -/
def tableL320 : K := ((logTwo320 : Int) : K) * 2 ^ (-320 : Int)

theorem table_log320 {e : K → K} (he : IsExp e) {h : K} (u : Unit 256 h) : IsTwo e h tableL320 := by
  have t := inside_exp he (by omega) tablesLog
  have o := u.one
  unfold tableL320 IsTwo
  generalize e (((logTwo320 : Int) : K) * 2 ^ (-320 : Int)) = y at *
  rw [show ((2 ^ 279 - 1 : Nat) : Int) = 2 ^ 279 - 1 by decide, show ((2 ^ 279 + 1 : Nat) : Int) = 2 ^ 279 + 1 by decide,
    Ring.intCast_sub, Ring.intCast_add, Ring.intCast_one, cast_pow] at t
  have p := pow_pos (K := K) 278
  have q : h / 8388608 * 2 ^ 279 = 1 := by grind
  constructor <;> apply le_of_mul p <;> grind

theorem reduced256_near {h : K} (u : Unit 256 h) {V : Nat} (lv : V < 2 ^ 276) {neg : Bool} {t : Nat} {k : Int} (r : reduced256 V neg = some (t, k)) :
    k.natAbs ≤ 2 ^ 22 ∧ -h ≤ (if neg then -val h V else val h V) - ((k : K) * tableL320 + val h t) ∧
    (if neg then -val h V else val h V) - ((k : K) * tableL320 + val h t) ≤ 2 * h := by
  unfold reduced256 at r
  dsimp only at r
  have kl : V / 2 ^ 216 * 0xb8aa3b295c17f0bb / 2 ^ 103 < 2 ^ 21 := by omega
  generalize V / 2 ^ 216 * 0xb8aa3b295c17f0bb / 2 ^ 103 = n at *
  have o := u.one
  have hp := u.pos
  have tl : (tableL320 : K) * 2 ^ 64 = val h logTwo320 := by
    unfold tableL320 val
    have : (2 : K) ^ (-320 : Int) * 2 ^ (64 : Nat) = h := by
      have a : (2 : K) ^ (-320 : Int) * 2 ^ (64 : Nat) = 2 ^ (-(256 : Nat) : Int) := by
        rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; rfl
      have b : (2 : K) ^ (-(256 : Nat) : Int) * 2 ^ 256 = 1 := by rw [Field.zpow_neg_natCast]; grind
      rw [a]; grind
    rw [Semiring.mul_assoc, this]
  have cutoff : ∀ M : Nat, val h (M / 2 ^ 64) * 2 ^ 64 ≤ val h M ∧ val h M ≤ (val h (M / 2 ^ 64) + h) * 2 ^ 64 := by
    intro M
    have a := val_mono u (Nat.div_mul_le_self M (2 ^ 64))
    have b := val_mono u (show M ≤ (M / 2 ^ 64 + 1) * 2 ^ 64 by omega)
    rw [val_mul, cast_nat_pow] at a b
    rw [val_add, val_one] at b
    exact ⟨a, b⟩
  have p := pow_pos (K := K) 64
  have c1 := cutoff (n * logTwo320)
  rw [Nat.mul_comm n logTwo320, val_mul, ← tl] at c1
  have c2 := cutoff logTwo320
  rw [← tl] at c2
  rw [Nat.mul_comm n logTwo320] at r
  generalize logTwo320 * n / 2 ^ 64 = H at *
  generalize logTwo320 / 2 ^ 64 = l0 at *
  have c1 : val h H ≤ ((n : Int) : K) * tableL320 ∧ ((n : Int) : K) * tableL320 ≤ val h H + h := by
    constructor <;> apply le_of_mul p <;> grind
  have c2 : val h l0 ≤ tableL320 ∧ tableL320 ≤ val h l0 + h := by
    constructor <;> apply le_of_mul p
    · exact c2.1
    · exact c2.2
  split at r
  · next g =>
    have hv : val h V = val h H + val h (V - H) := by rw [← val_add]; congr 1; omega
    split at r
    · next ng =>
      split at r
      · next g2 =>
        cases r
        have hl : val h l0 = val h (V - H) + val h (l0 - (V - H)) := by rw [← val_add]; congr 1; omega
        refine ⟨by omega, ?_⟩
        rw [ng, Ring.intCast_sub, Ring.intCast_neg, Ring.intCast_one]
        simp only [ite_true]
        constructor <;> grind
      · cases r
    · next ng =>
      cases r
      refine ⟨by omega, ?_⟩
      simp only [ng]
      constructor <;> grind
  · cases r

/-! ### e^x -/

theorem middle256_near {e : K → K} (he : IsExp e) {x z : Ball} {p : Int} (r : middle256 x p = some z) :
    Holds (e ((x.m : K) * 2 ^ x.e)) z := by
  unfold middle256 at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨-, -, m0, lm, -, -, lx⟩ := g
  have u := unit_of (K := K) (n := 256) (by decide)
  generalize (2 : K) ^ (-(256 : Nat) : Int) = h at u
  have o := u.one
  have hp := u.pos
  have hs := u.small
  split at r
  case h_2 => cases r
  next t k hr =>
  split at r
  case isFalse => cases r
  next ht =>
  cases r
  have l1 : 1 ≤ len x.m.natAbs := by unfold len; split <;> omega
  have lv : shift x.m.natAbs (x.e + 256) < 2 ^ 276 := by
    have l := lt_len x.m.natAbs
    unfold shift
    split
    · have : x.m.natAbs * 2 ^ (x.e + 256).toNat < 2 ^ (len x.m.natAbs).toNat * 2 ^ (x.e + 256).toNat :=
        Nat.mul_lt_mul_of_pos_right l (Nat.two_pow_pos _)
      rw [← Nat.pow_add] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega)))
  have sn := shift_near (K := K) x.m.natAbs (x.e + 256)
  generalize shift x.m.natAbs (x.e + 256) = V at *
  obtain ⟨kl, d1, d2⟩ := reduced256_near u lv hr
  obtain ⟨p1, p2, p3, p4⟩ := part256_near he u ht
  obtain ⟨z1, z2⟩ := powers_near he u (table_log320 he u) k kl
  -- the middle, and what the reduction left of it
  have ax : ((x.m.natAbs : Int) : K) * 2 ^ (x.e + 256) * h = ((x.m.natAbs : Int) : K) * 2 ^ x.e := by
    rw [Field.zpow_add two_ne, show ((2 : K) ^ (256 : Int)) = 2 ^ (256 : Nat) from Field.zpow_natCast 2 256]; grind
  have s1 := OrderedRing.mul_le_mul_of_nonneg_right sn.1 (Std.le_of_lt hp)
  have s2 := OrderedRing.mul_le_mul_of_nonneg_right sn.2 (Std.le_of_lt hp)
  rw [ax] at s1 s2
  have vv : ((V : Int) : K) * h = val h V := rfl
  rw [vv] at s1
  rw [show (((V : Int) : K) + 1) * h = val h V + h by unfold val; grind] at s2
  have dd : ∃ d : K, (x.m : K) * 2 ^ x.e = (k : K) * tableL320 + val h t + d ∧ -(3 * h) ≤ d ∧ d ≤ 3 * h := by
    refine ⟨(x.m : K) * 2 ^ x.e - ((k : K) * tableL320 + val h t), by grind, ?_⟩
    by_cases n : x.m < 0
    · simp only [n, decide_true, ite_true] at d1 d2
      rw [show (x.m.natAbs : Int) = -x.m by omega, Ring.intCast_neg] at s1 s2
      constructor <;> grind
    · simp only [n, decide_false] at d1 d2
      rw [show (x.m.natAbs : Int) = x.m by omega] at s1 s2
      constructor <;> grind
  obtain ⟨d, xd, e1, e2⟩ := dd
  have ed := exp_small he e1 e2 (by grind)
  rw [xd, he.add, he.add]
  clear xd e1 e2 s1 s2 ax vv sn d1 d2 hr
  have q := zpow_pos (K := K) k
  unfold Holds
  dsimp only
  have w : ∀ n : Int, (n : K) * 2 ^ (k - 254) = 2 ^ k * (4 * ((n : K) * h)) := by
    intro n
    have c := Field.zpow_add two_ne (a := (2 : K)) (k - 254) 254
    rw [show k - 254 + 254 = k by omega, show ((2 : K) ^ (254 : Int)) = 2 ^ (254 : Nat) from Field.zpow_natCast 2 254] at c
    rw [c]; grind
  rw [w, w, Ring.intCast_sub, Ring.intCast_add, show (((56 : Nat) : Int) : K) = 56 from Ring.intCast_ofNat 56]
  have vp : ((expPart256 t : Int) : K) * h = val h (expPart256 t) := rfl
  rw [show (((expPart256 t : Int) : K) - 56) * h = val h (expPart256 t) - 56 * h by rw [← vp]; grind,
    show (((expPart256 t : Int) : K) + 56) * h = val h (expPart256 t) + 56 * h by rw [← vp]; grind]
  generalize val h (expPart256 t) = P at *
  generalize e (val h t) = E at *
  generalize e d = D at *
  generalize e ((k : K) * tableL320) = Z at *
  generalize (2 : K) ^ k = Q at *
  -- Z E D near Q E
  have m1 := OrderedRing.mul_le_mul_of_nonneg_right p4 (Std.le_of_lt hp)
  have m2 := OrderedRing.mul_nonneg p3 (Std.le_of_lt hp)
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right hs m2
  have m4 := OrderedRing.mul_nonneg m2 (Std.le_of_lt hp)
  have ED1 := OrderedRing.mul_le_mul_of_nonneg_left (show 1 - 6 * h ≤ D by grind) p3
  have ED2 := OrderedRing.mul_le_mul_of_nonneg_left (show D ≤ 1 + 6 * h by grind) p3
  have ED0 := OrderedRing.mul_nonneg p3 (show 0 ≤ D by grind)
  have hED := OrderedRing.mul_le_mul_of_nonneg_right ED2 (Std.le_of_lt hp)
  rw [Semiring.mul_assoc Z E D]
  have a := OrderedRing.mul_le_mul_of_nonneg_right z1 ED0
  have b := OrderedRing.mul_le_mul_of_nonneg_right z2 ED0
  rw [Semiring.mul_assoc] at a b
  constructor
  · refine Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left ?_ (Std.le_of_lt q)) a
    grind
  · refine Std.le_trans b (OrderedRing.mul_le_mul_of_nonneg_left ?_ (Std.le_of_lt q))
    grind

theorem any_near {e : K → K} (he : IsExp e) {x z : Ball} {p : Int} (r : anyMiddle x p = some z) : Holds (e ((x.m : K) * 2 ^ x.e)) z := by
  unfold anyMiddle at r
  split at r
  · next y hy => cases r; exact middle_near he hy
  · exact middle256_near he r

/-- If x is in the ball a, and `exp` of a gives a ball, then e^x is in it. -/
theorem exp_sound {e : K → K} (he : IsExp e) {x : K} {a c : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) (r : exp a p = .ok c) :
    Holds (e x) c := by
  unfold exp at r
  split at r
  · next z hz =>
    split at r
    · cases r
    next r1 =>
    obtain ⟨y, hy, r⟩ := bind_ok r
    obtain ⟨d, hd, r⟩ := bind_ok r
    exact rest_sound he r1 hx (round_sound (any_near he hz) hy) hd r
  · exact expLong_sound he hp hx r

end

/-! ### 256 bits are enough -/

theorem high256_le {A B b : Nat} (l : B ≤ b) : high256 A B * 2 ^ 256 ≤ A * b :=
  Nat.le_trans (high256_nat A B).1 (Nat.mul_le_mul_left A l)

/-- Every sum of the series, on the way too: `horner256 u l` is one of them for each end l of the list. -/
theorem horner256_fits {u : Nat} (hu : u ≤ 2 ^ 241) : ∀ l : List Nat, (∀ f ∈ l, f ≤ 2 ^ 255) → horner256 u l < 2 ^ 255 + 2 ^ 241 := by
  intro l
  induction l with
  | nil => intro _; unfold horner256; decide
  | cons f fs ih =>
    intro h
    have hf := h f (List.mem_cons_self ..)
    have hr := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    cases fs with
    | nil => unfold horner256; omega
    | cons g gs =>
      unfold horner256
      have := high256_le (A := horner256 u (g :: gs)) hu
      omega

/-- The numbers of `expPart256` t, for t < 23/32: the sums of the series, g, the product of the tables, and e^t itself. -/
theorem fits256 {T : Nat} (ht : T < 23 * 2 ^ 251) :
    let u := T % 2 ^ 241
    let g := u + high256 (high256 u u) (horner256 u inverses256)
    let e := high256 (high256 (exps32.getD (T / 2 ^ 251) 0) (exps1024.getD (T / 2 ^ 246 % 32) 0)) (exps32768.getD (T / 2 ^ 241 % 32) 0)
    (∀ k, horner256 u (inverses256.drop k) < 2 ^ 256) ∧ g < 2 ^ 256 ∧ e < 2 ^ 256 ∧ expPart256 T < 2 ^ 256 := by
  have hu : T % 2 ^ 241 ≤ 2 ^ 241 := by omega
  have hi : ∀ f ∈ inverses256, f ≤ 2 ^ 255 := by decide
  have a := horner256_fits hu inverses256 hi
  have s := high256_le (A := T % 2 ^ 241) hu
  have g := high256_le (A := high256 (T % 2 ^ 241) (T % 2 ^ 241)) (Nat.le_of_lt a)
  have ta := sizes256.1 (T / 2 ^ 251) (by omega)
  have tb := sizes256.2.1 (T / 2 ^ 246 % 32) (by omega)
  have tc := sizes256.2.2 (T / 2 ^ 241 % 32) (by omega)
  have d := high256_nat (exps32.getD (T / 2 ^ 251) 0) (exps1024.getD (T / 2 ^ 246 % 32) 0)
  have d := Nat.le_trans d.1 (Nat.mul_le_mul_right _ ta)
  dsimp only
  unfold expPart256
  dsimp only
  generalize high256 (T % 2 ^ 241) (T % 2 ^ 241) = S at *
  generalize high256 S (horner256 (T % 2 ^ 241) inverses256) = G at *
  generalize high256 (exps32.getD (T / 2 ^ 251) 0) (exps1024.getD (T / 2 ^ 246 % 32) 0) = D at *
  have c := high256_le (A := D) (show exps32768.getD (T / 2 ^ 241 % 32) 0 ≤ 51 * 2 ^ 256 / 100 by omega)
  generalize high256 D (exps32768.getD (T / 2 ^ 241 % 32) 0) = P at *
  have q := high256_le (A := P) (show T % 2 ^ 241 + G ≤ 2 ^ 242 by omega)
  refine ⟨fun k => Nat.lt_trans (horner256_fits hu _ (fun f hf => hi f (List.mem_of_mem_drop hf))) (by decide), by omega, by omega, by omega⟩

end Edoxa.Ball
