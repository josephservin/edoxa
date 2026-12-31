/-
`sin` and `cos` of `precise` for up to 244 bits (edoxac/runtime/quick256.h), and `sin` and `cos` for all.

The steps are those of QuickTrig.lean with 256 bits behind the point: x = k pi/2 +- t, t = i/32 + j/1024 + u with u < 2^-10, sin u is a sum of 10 terms, and
cos u = 1 - 2 sin^2 (u/2). The error is 56 units at the end. What does not depend on the number of bits is taken from QuickTrig.lean.

* `trigs32`, `trigs1024`, `oddsRight`   each number of the tables is right: the kernel computes it again with `sinCosLong`
* `tableTurn256`   the number of the table for a quarter turn has a sine near 1 and a cosine near 0. That is all we need of pi
* `alternate_near` a series with changing signs, of any length
* `sinSmall256_near`, `trigPart256_near`, `trig256_near`   sin u; sin t and cos t; sin x and cos x for the middle of a ball
* `sinCos_sound`, `sin_sound`, `cos_sound`   **if x is in the ball a, and `sin` (`cos`) of a gives a ball, then sin x (cos x) is in it**
* `trig_fits256`   nothing is longer than the 256 bits it has in the runtime, and no difference is negative
-/
import EdoxaProofs.QuickExp256
import EdoxaProofs.QuickTrig
namespace Edoxa.Ball
open Lean.Grind
set_option exponentiation.threshold 400

/-! ### The model -/

/-- sin (i/32) 2^255 -/
def sines32 : List Nat := [
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x03ffd555dddd0dd195fc826eda8f232af2bc86976308889e3e080ac8ad3f5ef2,
  0x07feaabbbb53b6ad2e92cd97b496a5657d83a6fddce5f96be17ea9c06c5abdb1,
  0x0bfb808192a8720d7e168c00280d0803f2c842fa61c9fad566f573c8ed90fbf7,
  0x0ff5577743771ae5034d43390fc4fc2d2cca813daf338c42003ccaf82cfeb18f,
  0x13eb312c5d66cb51f599ad9b2e43eaca1c628a15dab5244f4dc6dce9b11a7fef,
  0x17dc102fbaf2b515ab50e23c97c2b12c3b4d79cb700c4f7b9602f26facd35807,
  0x1bc6f84edc6199670695a9ec32ac1722937519b63b47b46195a4b63688e0e692,
  0x1faaeed4f31576ba89debdc7351e8b1aeeab3b3246beda92c4c6b84357c99878,
  0x2386fac98d70eca303b7f06e7fa3ff18dd976f30c75e303c10fc2315b1cf0fa1,
  0x275a252ed3a7b00103d550487839a7144301ffd6d9f592a15234bbd882fc2a38,
  0x2b23793f45eb2e5f1d2eb0ff832b9148774136cb3a500123582d7133a9e6fe48,
  0x2ee204aaec8427a454a33ad124c6f2ec289907faa945357d9f97126f1207e736,
  0x3294d7d3ea8d894b18f60cbe05420508ebee29b458523cab7f5942e5541b8e23,
  0x363b060a642c2d28ede9a33057362956381b505a0443d05b1b927c5a20a1a461,
  0x39d3a5c7a94a3db40dd7b494759fd810bb4dfa3bcdd6871d54d8e6dbaf630556,
  0x3d5dd0e8960bdfd0ec9786c9fb06f6ccc97a2da7e5789e6ac5981b49e9506da3,
  0x40d8a4e71a6552d273287c684fea6b553a103619654a8d4983a641d9694a692e,
  0x44434312da70edd918998809981129390060a1d2e58b31be5bed7c56f4122cff,
  0x479cd0c8d95d309151fd27a0ead1ffea10a0bea378cd1111850a7bfe647e72e3,
  0x4ae477aa21087605c8e24de95504f428afd30d0ab75d887afc611953222db0f5,
  0x4e1965d158a0ab778292b627c2bcc8e5352a3e6be758d645473151415ebdc8c1,
  0x513ace073ce1aac1293e195aafaa02e0c16330b0658ecf5bdd85be6fa56b3798,
  0x5447e7f5ecd46ea3f179e3b77cf121cc907bf3fdf39afc5e64c2a48f63789516,
  0x573ff05afe3c3596cb370eb578a0524423b3a3e1323212fe3a99fa9966822658,
  0x5a2229384d2cba9482c89bb2a1a52ce888f8219f595899fbe881903f1575a557]
/-- cos (i/32) 2^255 -/
def cosines32 : List Nat := [
  0x8000000000000000000000000000000000000000000000000000000000000000,
  0x7ff00055549f4ac4abb6d2764a4a37dca0ce2976a5330fe2bcd1c76d8bc183da,
  0x7fc0055527d34d328387b99426f10adc7c0233742d14945efff8317361f32368,
  0x7f701afdf9ae6d31902b535f8db5946fe1c09ec75cb0fd56fab508ff6c0bfbd7,
  0x7f005549f56f4db68f35094efb78c672b24dd5cc3c1fc1884b16ed99f3813678,
  0x7e70d029f310a1c5b6b063b74622df854ee38d50b7c915660874a8a2763cb512,
  0x7dc1af7e7b386e96737f3c9234bf7509f51ac433f4e6d9c4cdbc1fa7cfa1d52b,
  0x7cf31f0ecf45b7b79714b5d72daf6ce08febfd17f08f04fe3def480d5f6925b1,
  0x7c05527df7ba85d3c1e99e5cafca7c520a136df3cf6e25011f7cf609e4a22a8e,
  0x7af8853ddbbe9efd060ed45abc213c1940680e71e07c15d71dceb11e0b46973e,
  0x79ccfa8064f4fe9bd74cab931ed5c43b8815f5ab4f880f7224a9a843472c23e8,
  0x7882fd26b35b03d33ea2702139290221a8a156456aa6fd8483d27b5ab5836cc7,
  0x771adfae6564482966c8eedb9a69d23f13171db04edb02710b829c01df0048f3,
  0x7594fc1cf900fe89dc9bcb413c8b53c78ae429185274752590aac132d0a1b3f0,
  0x73f1b3e94ab67d8b5b5508f2a0ce6802bfae0995322adf83214bf353b7f15b95,
  0x72316fe3386a10d59e8d0ac8091478a3502a38089015fad580fc8a218c2cd77a,
  0x7054a0196df53e76deeeced17d7d6cc2ab2b359d44fa1f55eb91a8579f458cf4,
  0x6e5bbbbd62103828b4798f1f5bc0674e49cf656d31421daa2917aa03f5bf90f2,
  0x6c4741058a93188eeab0f7de060d4d29baf5937b2e92362ba2589e51353f07ea,
  0x6a17b50dcf80b466f818e17b1e46c9826c37c69a658eafe65b465079120a13fe,
  0x67cda3b644be12e2dff3a86e9f984757bde60f6800bcd12b4387a100222821ee,
  0x65699f8032c7f2f41025de079d33507353b9fc3cc3d3c05921ebdf41d9ed8a24,
  0x62ec4169772401863e03e9474c0f1a4027c176a67c9b2ae91b29c4db8b6f356a,
  0x605628c645b573885d1bd1f75c8658ad75e5c5f6a1ab7da83d245374bef4d536,
  0x5da7fb1954847b9f60a8c1ce5cecc9da705fdc79073f227372577422f1aabae1,
  0x5ae263ea7bed748ad63c3667a58d24c69f39db72f3a7f3a8cece29f736b5c874]
/-- sin (j/1024) 2^255 -/
def sines1024 : List Nat := [
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x001fffffaaaaaaeeeeeed4ed4edab4c7bd6bce76a7a1a454ed1c79a84585b057,
  0x003ffffd55555dddddd0dd0ddc6bff9ccee01369daba7b29290d34f047ae9fbc,
  0x005ffff7000040cccbeea0ebcaf8ad454948b6a9aa54705a009ef33fa310762f,
  0x007fffeaaaabbbbbb53b53cc593724c59071298c92e5f863e220292cf4f1b5a6,
  0x009fffd6555896aa8baa294ec5dc247f82ed889421ea0ce57d4e10c06f742211,
  0x00bfffb8000819992a83abb3332105b82ee74ad3e691301f0d6d231e130e6962,
  0x00dfff8daabc2c8741bb1396df88b35170a1de8f9736caa242230b73237ee858,
  0x00ffff55557777743743a2730910808665251ec3196c83094a1a246ce6ce2552,
  0x011fff0d003d825efc6601cbcfcd0c7dc37b5aa9a616f78a0c7d50c9de082ec8,
  0x013ffeb2ab12d545d515a9bc6ca75f8ed2abc5eed2ac96c24e8b3808d4fb0c91,
  0x015ffe4455fd18260f46526e10776f29a20ff5634d4209660b2d9cb3cb5e37c1,
  0x017ffdc0010332fba8417506bf093578e77cea9642ec0de95ad5b1a508ef349f,
  0x019ffd23ac2d6dc0ddfbe1bd78a08a1688490b556655fbb8019e184699d84031,
  0x01bffc6d5785906daa6b7201033be99aff7bf9ea8a600bcf03d77f1657eeeb3e,
  0x01dffb9b031702f726dcdefea3135a80e70f3369ae705df4c037b9e8d97e163e,
  0x01fffaaaaeeeed4ed549c6560f889ee53160c0fbfab1201203bf60decc2d8eab,
  0x021ff99a5b1c5761cdaee867eed8e43ebac3029c363d28df1cea861844c3d3d8,
  0x023ff86807b04917cd62ad6c1f44246b3bfef05b6bc84743b1aa7d1c1c686739,
  0x025ff711b4bdea52266c005d0fef6e9e32d9f533b1bf4561363588182d3ea286,
  0x027ff595625aa2ea8cd990c56667531f250a743d3e37074b287d72d3f85ff6cb,
  0x029ff3f1109e3ab1c0198e9d2736b2addee249bb12a512eb56ffab6c6bd8a3af,
  0x02bff222bfa2f96e0e51f5a390623a3c364b64edd6c7a908381f7c8ecf72913f,
  0x02dff0286f85c6d9afb98002cb9dddefdc01bc5eaec6cad3a672c111dba0647e,
  0x02ffee0020664aa0f7f15a8a9399b39bc24517472f1bd63582bf2ebe2763283c,
  0x031feba7d2670c605b5fb76edba69dbf4e0d19eebebe109600b29cbc67437ff7,
  0x033fe91d85ad93a2468b5f377b074d5bed0bc2e49e21747108868deeefca55bf,
  0x035fe65f3a6287dcc578626dcd5b3b76c0d36f21729e5d0120633a1c536205d0,
  0x037fe36af0b1d06ef906119527815be281f13be9e91ac4105e593fb0d3999640,
  0x039fe03ea8cab49e584e641aebe77316caad4e2948c60debc03ab235bbe41bbd,
  0x03bfdcd862dffb93bc06fa2af24729ac708e8e3867c9729f9ac6af0c301618af,
  0x03dfd9361f280c5831e3e8b4dd1f3301f7fd08b6626f420c8b40625b39c82c01]
/-- cos (j/1024) 2^255 -/
def cosines1024 : List Nat := [
  0x8000000000000000000000000000000000000000000000000000000000000000,
  0x7ffffc0000055555527d27d34d34d3283833e2bf4acfe8459dab5f4190c56315,
  0x7ffff000005555549f49f56f56f4db6477fb4d5e32696b20bb9401c079f69a5e,
  0x7fffdc0001affff7e6667b3a8386e721c9a87e7dc42975c1ec832dfc146ba41f,
  0x7fffc00005555527d27df7df7ba8158b8481c8195aa04166acb52da3613b623f,
  0x7fff9c000d0554a7b8e8664d1f4bd6b7885a2d73a7da9968c558a78c290a56b0,
  0x7fff70001afffdf999ae6db656203115692a25a315abb5d5885f2b590864e757,
  0x7fff3c003205503a1f9171917a80fa182f8c01cb2752662d8c518fb5f555dc34,
  0x7fff0000555549f4a01a0196dada0c19141e2ca8ac2d8f2fb2587c13a6255bc9,
  0x7ffebc0088afe8ef1baf69bd66cde7e85c412fb5d5b1a7f8d913d0987921eaa0,
  0x7ffe7000d05529ee3dbba2340acba3dd92cacb8d1b7a668777019b69e0c61b10,
  0x7ffe1c01310508715cdf5f55761495af1283282d599565f2f5de0d5e1078a406,
  0x7ffdc001afff7e667b3a81930487d45f8c77d968fb41c8e29b5e41556ca1c8dc,
  0x7ffd5c02530483d646cda5523edf945c30f6d7a2ea428d83bd1eac9f843dd46d,
  0x7ffcf00320540e8819fa12b6d1628decb39c495cbec8493b8893c17bdaf5d802,
  0x7ffc7c041eae119dfc25cd50f2622e8cd0f1bcbc4ee0168158e57c6062215381,
  0x7ffc000555527d28a28a03a5ef3567228826e90dc6920f4a090d191ab563f94a,
  0x7ffb7c06cc013db371329e85efb79f7a1ecff2de2785ec7e89f318c11d617691,
  0x7ffaf0088afa3bc87c36301eedabdd766e5e32567eef6357b9bc8ec433da5304,
  0x7ffa5c0a9afd5b6c892e02b956bdb52e0d3f636b5817f60f4e8a4e013cb83ef8,
  0x7ff9c00d054a7b9310f68706cd345731b226bd8ae08b63c9c5def9cb8f8ce116,
  0x7ff91c0fd3a1758a41c0e1e6f4c84baab5508f2287988874cb52cd38b24b91d8,
  0x7ff8701310421c5f017ed981266a6456b8468f9a6d9d3596edc7f4647726dc5e,
  0x7ff7bc16c5ec3c38f0b2e18c3f2a7dd40b5232c5da428d4ac2a265bb696d26d2,
  0x7ff7001affdf99ae6dae86977bcf24ae09ae120028608058f9d2d776920105c3,
  0x7ff63c1fc9dbf1109849f8206c148055dd0d56f9274d077da09ea9ea0dab685a,
  0x7ff570253020f5af561ff13a75f174273b73948641ae655d6e04e1b23d627f66,
  0x7ff49c2b3f6e51155759bf841aae2df5e0c288dc60e1b808d1f20330fc1f45d2,
  0x7ff3c0320503a23c1c17a81d2d07dedba55a28261b9ff478c062b2474dec2e98,
  0x7ff2dc398ea07cb7fa826a476112ae4bc640c2d5fe4c3c9247a153f73dc6d1d8,
  0x7ff1f041ea8467dc25931f500c05b5418e2a6e98669223b664aeb1dfc6b976a6,
  0x7ff0fc4b276eddd6b49f3756839da0ea0f4c0b955c365ed6ea57595894014312]
/-- 2^256 / q!, for q = 3, 5, ..., 19 -/
def oddInverses : List Nat := [
  0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0x0222222222222222222222222222222222222222222222222222222222222222,
  0x000d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d,
  0x00002e3bc74aad8e671f5583911ca002e3bc74aad8e671f5583911ca002e3bc7,
  0x0000006b99159fd5138e3f9d1f92e0df71c7880adcbc46daaab1643c04a7fbe3,
  0x00000000b092309d43684be51c198e91d7b4269d9babdfa238e3994206980d1a,
  0x0000000000d73f9f399dc0f88ec32b58774657f48f5eaf6383ed943c0c38ccdc,
  0x000000000000ca963b81856a53593028cbbb8d7ff53ba468d621d08b83cf4484,
  0x0000000000000097a4da340a0ab92650f61dbdcb3a5abf5ba0d03143c6bf7bb5]
/-- pi / 4 2^320 -/
def quarter320 : Nat := 0xc90fdaa22168c234c4c6628b80dc1cd129024e088a67cc74020bbea63b139b22514a08798e3404dd

/-- 1/q! - v/(q+2)! + v^2/(q+4)! - ... for the numbers 1/q!, 1/(q+2)!, ... -/
def alternate (v : Nat) : List Nat → Nat
  | [] => 0
  | [f] => f
  | f :: fs => f - high256 (alternate v fs) v

/-- sin u 2^256 for u = U / 2^256 < 2^-10. -/
def sinSmall256 (U : Nat) : Nat :=
  let v := high256 U U
  U - high256 (high256 U v) (alternate v oddInverses)

/-- sin and cos of i/32 + j/1024, 2^254 times. -/
def pairS256 (i j : Nat) : Nat := high256 (sines32.getD i 0) (cosines1024.getD j 0) + high256 (cosines32.getD i 0) (sines1024.getD j 0)
def pairC256 (i j : Nat) : Nat := high256 (cosines32.getD i 0) (cosines1024.getD j 0) - high256 (sines32.getD i 0) (sines1024.getD j 0)

/-- sin t 2^254 and cos t 2^254 for t = T / 2^256. -/
def trigPart256 (T : Nat) : Nat × Nat :=
  let u := T % 2 ^ 246
  let a := sinSmall256 u
  let b := 2 * high256 (sinSmall256 (u / 2)) (sinSmall256 (u / 2))
  let s := pairS256 (T / 2 ^ 251) (T / 2 ^ 246 % 32)
  let c := pairC256 (T / 2 ^ 251) (T / 2 ^ 246 % 32)
  (s - high256 s b + high256 c a, c - high256 c b - high256 s a)

/-- The number k of quarter turns next to V / 2^256, whether they are too many, and the rest. -/
def quarters256 (V : Nat) : Nat × Bool × Nat :=
  let k := (V / 2 ^ 216 * 0xa2f9836e4e441529 + 2 ^ 103) / 2 ^ 104
  let H := 2 * k * quarter320 / 2 ^ 64
  if H ≤ V then (k, false, V - H) else (k, true, H - V)

/-- Sine and cosine of the middle of the ball, if it is for this. -/
def trig256 (x : Ball) (p : Int) : Option (Ball × Ball) :=
  if 4 ≤ p ∧ p ≤ 244 ∧ x.m ≠ 0 ∧ len x.m.natAbs ≤ 256 ∧ -2 ^ 40 ≤ x.e ∧ x.e ≤ 20 ∧ len x.m.natAbs + x.e ≤ 20 ∧
      p - 244 ≤ len x.m.natAbs + x.e then
    let q := quarters256 (shift x.m.natAbs (x.e + 256))
    if q.2.2 < 26 * 2 ^ 251 then
      let t := trigPart256 q.2.2
      let r := turned q.1 (if q.2.1 then -(t.1 : Int) else t.1) t.2
      some ({ m := if x.m < 0 then -r.1 else r.1, r := 56, e := -254 }, { m := r.2, r := 56, e := -254 })
    else none
  else none

/-- With 128 bits, or else with 256. -/
def anyTrig (x : Ball) (p : Int) : Option (Ball × Ball) := match quickTrig x p with
  | some z => some z
  | none => trig256 x p

/-- `sin_cos`. -/
def sinCos (x : Ball) (p : Int) : Result (Ball × Ball) :=
  match anyTrig x p with
  | some z => if 0 < len x.r + x.e then .error .tooFew else do
    let s ← round z.1 (p + 8)
    let c ← round z.2 (p + 8)
    trigRest x (s, c) p
  | none => sinCosLong x p

def sin (x : Ball) (p : Int) : Result Ball := do add (← sinCos x p).1 (lit 0) p
def cos (x : Ball) (p : Int) : Result Ball := do add (← sinCos x p).2 (lit 0) p

/-! ### The tables -/

theorem trigs32 : ∀ i : Nat, i < 26 → bothIn (sinCosLong { m := (i : Int), r := 0, e := -5 } 290)
    (sines32.getD i 0) (sines32.getD i 0 + 1) (cosines32.getD i 0) (cosines32.getD i 0 + 1) 255 = true := by decide +kernel
theorem trigs1024 : ∀ j : Nat, j < 32 → bothIn (sinCosLong { m := (j : Int), r := 0, e := -10 } 290)
    (sines1024.getD j 0) (sines1024.getD j 0 + 1) (cosines1024.getD j 0) (cosines1024.getD j 0 + 1) 255 = true := by decide +kernel
/-- The sine of a quarter turn is 1 and its cosine 0, but for 2^-278. -/
theorem tableTurn256 : bothIn (sinCosLong { m := ((2 * quarter320 : Nat) : Int), r := 0, e := -320 } 310) (2 ^ 278 - 1) (2 ^ 278 + 1) (-1) 1 278 = true := by decide +kernel
theorem oddsRight : ∀ i : Nat, i < 9 → oddInverses.getD i 0 * fact (3 + 2 * i) ≤ 2 ^ 256 ∧ 2 ^ 256 ≤ (oddInverses.getD i 0 + 1) * fact (3 + 2 * i) := by decide +kernel
/-- The tables put together: the cosine is no less than 1/2, and neither is above 1. -/
theorem pairs256 : ∀ i : Nat, i < 26 → ∀ j : Nat, j < 32 → high256 (sines32.getD i 0) (sines1024.getD j 0) ≤ high256 (cosines32.getD i 0) (cosines1024.getD j 0) ∧
    2 ^ 253 ≤ pairC256 i j ∧ pairC256 i j ≤ 2 ^ 254 ∧ pairS256 i j ≤ 2 ^ 254 := by decide +kernel

/-! ### No difference is negative -/

theorem high256_small {A V : Nat} (l : V ≤ 2 ^ 256) : high256 A V ≤ A := by
  have := high256_le (A := A) l
  omega

/-- The numbers get smaller, so what is taken away is not more than what is there. -/
theorem alternate_fits {v : Nat} (l : v ≤ 2 ^ 256) : ∀ fs : List Nat, fs.Pairwise (fun a b => b ≤ a) →
    (∀ f ∈ fs.head?, alternate v fs ≤ f) ∧ (∀ f g gs, fs = f :: g :: gs → high256 (alternate v (g :: gs)) v ≤ f) := by
  intro fs
  induction fs with
  | nil => intro _; exact ⟨by simp, by simp⟩
  | cons f fs ih =>
    intro d
    rw [List.pairwise_cons] at d
    have i := ih d.2
    cases fs with
    | nil => exact ⟨by simp [alternate], by simp⟩
    | cons g gs =>
      have a := i.1 g (by simp)
      have b := d.1 g (by simp)
      have c := high256_small (A := alternate v (g :: gs)) l
      refine ⟨?_, ?_⟩
      · intro f' h
        simp only [List.head?_cons, Option.mem_some_iff] at h
        subst h
        unfold alternate
        exact Nat.sub_le _ _
      · intro f' g' gs' h
        cases h
        omega

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
variable {sn cs : K → K}

/-! ### A series with changing signs -/

/-- 1/q! - y/(q+2)! + ... with n + 1 terms. -/
def altTail (y : K) (q : Nat) : Nat → K
  | 0 => 1 / ((fact q : Int) : K)
  | n + 1 => 1 / ((fact q : Int) : K) - y * altTail y (q + 2) n

theorem inv_step (q : Nat) : 1 / ((fact (q + 1) : Int) : K) ≤ 1 / ((fact q : Int) : K) := by
  have a := cast_pos (K := K) (fact_pos q)
  have b := cast_pos (K := K) (fact_pos (q + 1))
  have l := le_cast (K := K) (show (fact q : Int) ≤ fact (q + 1) by have := fact_pos q; have : 1 * fact q ≤ (q + 1) * fact q := Nat.mul_le_mul_right _ (by omega); show (fact q : Int) ≤ (((q + 1) * fact q : Nat) : Int); omega)
  have e : 1 / ((fact q : Int) : K) * ((fact q : Int) : K) = 1 := by rw [Field.div_mul_cancel]; grind
  have f : 1 / ((fact (q + 1) : Int) : K) * ((fact (q + 1) : Int) : K) = 1 := by rw [Field.div_mul_cancel]; grind
  have i := (inv_fact (K := K) q).1
  have m := OrderedRing.mul_le_mul_of_nonneg_left l i
  apply le_of_mul b
  rw [f]; grind

theorem altTail_range {y : K} (y0 : 0 ≤ y) (y1 : y ≤ 1 / 1048576) (n : Nat) : ∀ q, 0 ≤ altTail y q n ∧ altTail y q n ≤ 1 / ((fact q : Int) : K) := by
  induction n with
  | zero => intro q; have := inv_fact (K := K) q; unfold altTail; constructor <;> grind
  | succ n ih =>
    intro q
    have b := ih (q + 2)
    have c := inv_step (K := K) q
    have d := inv_step (K := K) (q + 1)
    have m0 := OrderedRing.mul_nonneg y0 b.1
    have m1 := OrderedRing.mul_le_mul_of_nonneg_right y1 b.1
    unfold altTail
    constructor <;> grind

theorem alternate_near {h : K} (u : Unit 256 h) {V : Nat} {y : K} (y0 : 0 ≤ y) (y1 : y ≤ 1 / 1048576) (hV : y - 7 * h ≤ val h V ∧ val h V ≤ y) (l : List Nat) :
    ∀ q, l ≠ [] → l.Pairwise (fun a b => b ≤ a) →
      (∀ i, i < l.length → l.getD i 0 * fact (q + 2 * i) ≤ 2 ^ 256 ∧ 2 ^ 256 ≤ (l.getD i 0 + 1) * fact (q + 2 * i)) →
      -(16 * h) ≤ val h (alternate V l) - altTail y q (l.length - 1) ∧ val h (alternate V l) - altTail y q (l.length - 1) ≤ 16 * h := by
  have hp := u.pos
  have hs := u.small
  have V1 : V ≤ 2 ^ 256 := le_of_val u (by rw [val_all u]; grind)
  induction l with
  | nil => intro q c; exact absurd rfl c
  | cons F fs ih =>
    intro q _ d t
    have t0 := t 0 (by simp)
    simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero] at t0
    have f := inv_near u t0.1 t0.2
    have fit := (alternate_fits V1 (F :: fs) d).2
    cases fs with
    | nil => simp only [alternate, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, altTail]; constructor <;> grind
    | cons G gs =>
      have r := ih (q + 2) (by simp) (List.pairwise_cons.mp d).2 (fun i hi => by
        have := t (i + 1) (by simp only [List.length_cons] at *; omega)
        rw [List.getD_cons_succ] at this
        rwa [show q + 2 + 2 * i = q + 2 * (i + 1) by omega])
      have fit := fit F G gs rfl
      have n := high256_near u (alternate V (G :: gs)) V
      have rg := altTail_range y0 y1 gs.length (q + 2)
      have i1 := (inv_fact (K := K) (q + 2)).2
      simp only [alternate, List.length_cons, Nat.add_sub_cancel] at r n fit ⊢
      rw [val_sub h fit, show altTail y q (gs.length + 1) = 1 / ((fact q : Int) : K) - y * altTail y (q + 2) gs.length from rfl]
      generalize 1 / ((fact (q + 2) : Int) : K) = c2 at *
      generalize altTail y (q + 2) gs.length = a at *
      have A0 := val_nonneg u (alternate V (G :: gs))
      generalize val h (high256 (alternate V (G :: gs)) V) = z at *
      generalize val h (alternate V (G :: gs)) = A at *
      generalize val h V = v at *
      generalize 1 / ((fact q : Int) : K) = c at *
      have m1 := OrderedRing.mul_le_mul_of_nonneg_left hV.2 A0
      have m2 := OrderedRing.mul_le_mul_of_nonneg_left hV.1 A0
      have m3 := OrderedRing.mul_le_mul_of_nonneg_right r.2 y0
      have m4 := OrderedRing.mul_le_mul_of_nonneg_right r.1 y0
      have m5 := OrderedRing.mul_le_mul_of_nonneg_left y1 (Std.le_of_lt hp)
      have m6 := OrderedRing.mul_le_mul_of_nonneg_right (show A ≤ 1 + 16 * h by grind) (Std.le_of_lt hp)
      have m7 := OrderedRing.mul_le_mul_of_nonneg_left hs (Std.le_of_lt hp)
      clear ih t d t0 V1 fit
      constructor <;> grind

/-! ### sin u -/

/-- The terms of the series, as `sinc_near` has them. -/
theorem altTail_sum (x : K) (n : Nat) : ∀ j, altTail (x * x) (2 * j + 1) n = 1 / ((fact (2 * j + 1) : Int) : K) * (1 + sum (sincRatio x) j n) := by
  induction n with
  | zero => intro j; simp only [altTail, sum]; grind
  | succ n ih =>
    intro j
    rw [show n + 1 = 1 + n by omega, sum_add, show 1 + n = n + 1 by omega]
    simp only [altTail, sum, prod, Nat.add_zero]
    rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, ih]
    have a := cast_pos (K := K) (fact_pos (2 * j + 1))
    have b := cast_pos (K := K) (show 0 < sinTerm (j + 1) by unfold sinTerm; exact Nat.mul_pos (by omega) (by omega))
    have f : ((fact (2 * (j + 1) + 1) : Int) : K) = ((sinTerm (j + 1) : Int) : K) * ((fact (2 * j + 1) : Int) : K) := by
      rw [← Ring.intCast_mul, ← Int.natCast_mul]
      congr 2
      show (2 * j + 2 + 1) * ((2 * j + 1 + 1) * fact (2 * j + 1)) = _
      unfold sinTerm
      grind
    rw [f]
    generalize sum (sincRatio x) (j + 1) n = s
    unfold sincRatio
    generalize ((fact (2 * j + 1) : Int) : K) = c at *
    generalize ((sinTerm (j + 1) : Int) : K) = d at *
    grind

theorem prod_odd (x : K) (n : Nat) : prod (sincRatio x) 0 (2 * n) * ((fact (4 * n + 1) : Int) : K) = x ^ (4 * n) := by
  have one : ∀ n, prod (sincRatio x) 0 (n + 1) * ((fact (2 * (n + 1) + 1) : Int) : K) = -(x * x) * (prod (sincRatio x) 0 n * ((fact (2 * n + 1) : Int) : K)) := by
    intro n
    have b := cast_pos (K := K) (show 0 < sinTerm (n + 1) by unfold sinTerm; exact Nat.mul_pos (by omega) (by omega))
    have f : ((fact (2 * (n + 1) + 1) : Int) : K) = ((sinTerm (n + 1) : Int) : K) * ((fact (2 * n + 1) : Int) : K) := by
      rw [← Ring.intCast_mul, ← Int.natCast_mul]
      congr 2
      show (2 * n + 2 + 1) * ((2 * n + 1 + 1) * fact (2 * n + 1)) = _
      unfold sinTerm
      grind
    rw [f]
    simp only [prod, Nat.zero_add]
    generalize prod (sincRatio x) 0 n = s
    unfold sincRatio
    generalize ((fact (2 * n + 1) : Int) : K) = c at *
    generalize ((sinTerm (n + 1) : Int) : K) = d at *
    grind
  induction n with
  | zero =>
    simp only [prod, Nat.mul_zero, Nat.zero_add, Semiring.pow_zero]
    rw [show ((fact 1 : Int) : K) = 1 from Ring.intCast_one]; grind
  | succ n ih =>
    have a := one (2 * n + 1)
    have b := one (2 * n)
    rw [show 4 * (n + 1) + 1 = 2 * (2 * n + 1 + 1) + 1 by omega, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, a, b, show 2 * (2 * n) + 1 = 4 * n + 1 by omega, ih,
      show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ]
    grind

theorem sin_series256 (t : IsTrig sn cs) {h : K} (u : Unit 256 h) {x : K} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 1024) :
    -h ≤ sn x - x * (1 - x * x * altTail (x * x) 3 8) ∧ sn x - x * (1 - x * x * altTail (x * x) 3 8) ≤ h := by
  have o := u.one
  have hp := u.pos
  rcases (show x = 0 ∨ 0 < x by grind) with z | p
  · rw [z, sin_zero t]; constructor <;> grind
  have q := pow_le x0 x1 20
  have e1 := prod_odd x 5
  rw [show 4 * 5 = 20 by rfl, show 2 * 5 = 10 by rfl] at e1
  rw [← e1] at q
  rw [show ((fact (20 + 1) : Int) : K) = 51090942171709440000 by
    rw [show fact (20 + 1) = 51090942171709440000 by decide]; exact Ring.intCast_ofNat 51090942171709440000] at q
  have n := sinc_near t p (by grind) (n := 10) (t := h / 2) (by grind) (by grind)
  have last : sum (sincRatio x) 0 10 = sum (sincRatio x) 0 9 + prod (sincRatio x) 0 10 := by
    rw [show (10 : Nat) = 9 + 1 by rfl, sum_add]
    simp only [sum, prod]
    grind
  have e2 := altTail_sum x 9 0
  rw [show ((fact (2 * 0 + 1) : Int) : K) = 1 from Ring.intCast_one, show altTail (x * x) (2 * 0 + 1) 9 = 1 / ((fact 1 : Int) : K) - x * x * altTail (x * x) 3 8 from rfl,
    show ((fact 1 : Int) : K) = 1 from Ring.intCast_one] at e2
  rw [last] at n
  have d : sn x / x * x = sn x := by rw [Field.div_mul_cancel]; grind
  generalize sum (sincRatio x) 0 9 = s at *
  generalize prod (sincRatio x) 0 10 = w at *
  generalize x * x * altTail (x * x) 3 8 = g at *
  have a := OrderedRing.mul_le_mul_of_nonneg_right (show -h ≤ sn x / x - (1 - g) by grind) x0
  have b := OrderedRing.mul_le_mul_of_nonneg_right (show sn x / x - (1 - g) ≤ h by grind) x0
  have c := OrderedRing.mul_le_mul_of_nonneg_left x1 (Std.le_of_lt hp)
  clear e1 e2 n q last o
  constructor <;> grind

theorem sinSmall256_near (t : IsTrig sn cs) {h : K} (u : Unit 256 h) {U : Nat} (hU : U ≤ 2 ^ 246) :
    sinSmall256 U ≤ U ∧ -(10 * h) ≤ val h (sinSmall256 U) - sn (val h U) ∧ val h (sinSmall256 U) - sn (val h U) ≤ 10 * h := by
  have o := u.one
  have hp := u.pos
  have hs := u.small
  have x0 := val_nonneg u U
  have x1 := val_mono u hU
  have x1 : val h U ≤ 1 / 1024 := by unfold val at x1 ⊢; rw [cast_nat_pow] at x1; grind
  have ser := sin_series256 t u x0 x1
  have hv := high256_near u U U
  have hw := high256_near u U (high256 U U)
  have l1 := high256_small (A := U) (V := U) (by omega)
  have y0 : 0 ≤ val h U * val h U := OrderedRing.mul_nonneg x0 x0
  have y1 : val h U * val h U ≤ 1 / 1048576 := by have := OrderedRing.mul_le_mul_of_nonneg_left x1 x0; grind
  have dec : oddInverses.Pairwise (fun a b => b ≤ a) := by decide
  have s1 := alternate_near u y0 y1 hv oddInverses 3 (by decide) dec oddsRight
  have g0 := altTail_range y0 y1 8 3
  rw [show oddInverses.length - 1 = 8 by rfl] at s1
  rw [show ((fact 3 : Int) : K) = 6 from Ring.intCast_ofNat 6] at g0
  have fa : alternate (high256 U U) oddInverses ≤ 2 ^ 256 :=
    Nat.le_trans ((alternate_fits (v := high256 U U) (by omega) oddInverses dec).1 (oddInverses.getD 0 0) (by simp [oddInverses])) (by decide)
  have l2 := high256_small (A := U) (V := high256 U U) (by omega)
  have l3 := high256_small (A := high256 U (high256 U U)) fa
  unfold sinSmall256
  dsimp only
  generalize alternate (high256 U U) oddInverses = A1 at *
  generalize high256 U U = V at *
  generalize high256 U V = W at *
  have n := high256_near u W A1
  refine ⟨Nat.sub_le _ _, ?_⟩
  rw [val_sub h (by omega)]
  generalize altTail (val h U * val h U) 3 8 = g at *
  generalize sn (val h U) = r at *
  have W0 := val_nonneg u W
  have A0 := val_nonneg u A1
  generalize val h (high256 W A1) = z at *
  generalize val h W = w at *
  generalize val h A1 = a at *
  generalize val h V = v at *
  generalize val h U = x at *
  generalize hy : x * x = y at *
  -- w is near x y
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left hv.1 x0
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left hv.2 x0
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right x1 (Std.le_of_lt hp)
  have m4 := OrderedRing.mul_le_mul_of_nonneg_right x1 y0
  have xy0 := OrderedRing.mul_nonneg x0 y0
  have w1 : -(8 * h) ≤ w - x * y ∧ w - x * y ≤ 0 := by constructor <;> grind
  have m5 := OrderedRing.mul_le_mul_of_nonneg_left s1.1 W0
  have m6 := OrderedRing.mul_le_mul_of_nonneg_left s1.2 W0
  have m7 := OrderedRing.mul_le_mul_of_nonneg_right w1.1 g0.1
  have m8 := OrderedRing.mul_le_mul_of_nonneg_right w1.2 g0.1
  have m9 := OrderedRing.mul_le_mul_of_nonneg_left g0.2 (Std.le_of_lt hp)
  have m10 := OrderedRing.mul_le_mul_of_nonneg_right (show w ≤ 1 / 1000000 by grind) (Std.le_of_lt hp)
  rw [show x * (1 - y * g) = x - x * y * g by grind] at ser
  constructor <;> grind

/-! ### sin t and cos t -/

/-- 1 - cos u -/
theorem versine256_near (t : IsTrig sn cs) {h : K} (u : Unit 256 h) {U : Nat} (hU : U ≤ 2 ^ 246) :
    -(15 * h) ≤ val h (2 * high256 (sinSmall256 (U / 2)) (sinSmall256 (U / 2))) - (1 - cs (val h U)) ∧
    val h (2 * high256 (sinSmall256 (U / 2)) (sinSmall256 (U / 2))) - (1 - cs (val h U)) ≤ 15 * h := by
  have hp := u.pos
  have hs := u.small
  obtain ⟨-, a⟩ := sinSmall256_near t u (U := U / 2) (by omega)
  generalize sinSmall256 (U / 2) = S at *
  have n := high256_near u S S
  rw [Nat.mul_comm, val_mul, show ((2 : Nat) : Int) = 2 by rfl, show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2, cos_half t]
  have x0 := val_nonneg u U
  have x1 := val_mono u hU
  have x1 : val h U ≤ 1 / 1024 := by have o := u.one; unfold val at x1 ⊢; rw [cast_nat_pow] at x1; grind
  have c1 := val_mono u (show U / 2 * 2 ≤ U by omega)
  have c2 := val_mono u (show U ≤ U / 2 * 2 + 1 by omega)
  rw [val_add, val_one, val_mul, show ((2 : Nat) : Int) = 2 by rfl, show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2] at c2
  rw [val_mul, show ((2 : Nat) : Int) = 2 by rfl, show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2] at c1
  have d := (near_angle t (x := val h (U / 2)) (y := val h U / 2) (t := h) (by grind) (by grind) (by grind)).1
  have r := sin_small t (y := val h U / 2) (by grind) (by grind)
  generalize sn (val h (U / 2)) = q at *
  generalize sn (val h U / 2) = s at *
  have S0 := val_nonneg u S
  generalize val h (high256 S S) = z at *
  generalize val h S = g at *
  have e1 : -(11 * h) ≤ g - s := by grind
  have e2 : g - s ≤ 11 * h := by grind
  have b := mul_bound (a := g - s) (b := g + s) (A := 11 * h) (B := 1 / 512) e1 e2 (by grind) (by grind)
  have e : (g - s) * (g + s) = g * g - s * s := by grind
  rw [e] at b
  constructor <;> grind

theorem tables256_near (t : IsTrig sn cs) {h : K} (u : Unit 256 h) {i j : Nat} (hi : i < 26) (hj : j < 32) :
    (-(16 * h) ≤ val h (pairS256 i j) - sn (((i : Int) : K) * 2 ^ (-5 : Int) + ((j : Int) : K) * 2 ^ (-10 : Int)) / 4 ∧
      val h (pairS256 i j) - sn (((i : Int) : K) * 2 ^ (-5 : Int) + ((j : Int) : K) * 2 ^ (-10 : Int)) / 4 ≤ 0) ∧
    (-(8 * h) ≤ val h (pairC256 i j) - cs (((i : Int) : K) * 2 ^ (-5 : Int) + ((j : Int) : K) * 2 ^ (-10 : Int)) / 4 ∧
      val h (pairC256 i j) - cs (((i : Int) : K) * 2 ^ (-5 : Int) + ((j : Int) : K) * 2 ^ (-10 : Int)) / 4 ≤ 8 * h) := by
  have a := both_sound t (by omega) (trigs32 i hi)
  have b := both_sound t (by omega) (trigs1024 j hj)
  have r := (pairs256 i hi j hj).1
  rw [t.addS, t.addC]
  have ua := trig_unit t (((i : Int) : K) * 2 ^ (-5 : Int))
  have ub := trig_unit t (((j : Int) : K) * 2 ^ (-10 : Int))
  have pos : ∀ {n : Nat} {y : K}, ((n : Int) : K) ≤ y * 2 ^ 255 → 0 ≤ y := by
    intro n y l
    have p := pow_pos (K := K) 255
    have z := le_cast (K := K) (show (0 : Int) ≤ n by omega)
    rw [Ring.intCast_zero] at z
    exact le_of_mul p (by grind)
  have a1 := pos a.1.1; have a2 := pos a.2.1; have b1 := pos b.1.1; have b2 := pos b.2.1
  have sa := half_val (m := 255) u a.1.1 a.1.2
  have ca := half_val (m := 255) u a.2.1 a.2.2
  have sb := half_val (m := 255) u b.1.1 b.1.2
  have cb := half_val (m := 255) u b.2.1 b.2.2
  have p1 := pair_near u (high256_near u _ _) ⟨a1, ua.1.2⟩ ⟨b2, ub.2.2⟩ sa cb
  have p2 := pair_near u (high256_near u _ _) ⟨a2, ua.2.2⟩ ⟨b1, ub.1.2⟩ ca sb
  have p3 := pair_near u (high256_near u _ _) ⟨a2, ua.2.2⟩ ⟨b2, ub.2.2⟩ ca cb
  have p4 := pair_near u (high256_near u _ _) ⟨a1, ua.1.2⟩ ⟨b1, ub.1.2⟩ sa sb
  unfold pairS256 pairC256
  rw [val_add, val_sub h r]
  clear a b a1 a2 b1 b2 sa ca sb cb ua ub pos r
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem trig_differences256 {T : Nat} (ht : T < 26 * 2 ^ 251) :
    let u := T % 2 ^ 246
    let a := sinSmall256 u
    let b := 2 * high256 (sinSmall256 (u / 2)) (sinSmall256 (u / 2))
    let s := pairS256 (T / 2 ^ 251) (T / 2 ^ 246 % 32)
    let c := pairC256 (T / 2 ^ 251) (T / 2 ^ 246 % 32)
    a ≤ 2 ^ 246 ∧ b ≤ 2 ^ 235 ∧ high256 s b ≤ s ∧ high256 c b ≤ 2 ^ 233 ∧ high256 s a ≤ 2 ^ 244 ∧ high256 c a ≤ 2 ^ 244 ∧ 2 ^ 253 ≤ c ∧ c ≤ 2 ^ 254 ∧ s ≤ 2 ^ 254 := by
  dsimp only
  obtain ⟨-, c1, c2, s2⟩ := pairs256 (T / 2 ^ 251) (by omega) (T / 2 ^ 246 % 32) (by omega)
  have a1 : sinSmall256 (T % 2 ^ 246) ≤ 2 ^ 246 := Nat.le_trans (Nat.sub_le _ _) (by omega)
  have a2 : sinSmall256 (T % 2 ^ 246 / 2) ≤ 2 ^ 245 := Nat.le_trans (Nat.sub_le _ _) (by omega)
  have b1 := high256_le (A := sinSmall256 (T % 2 ^ 246 / 2)) a2
  generalize pairS256 (T / 2 ^ 251) (T / 2 ^ 246 % 32) = s at *
  generalize pairC256 (T / 2 ^ 251) (T / 2 ^ 246 % 32) = c at *
  generalize sinSmall256 (T % 2 ^ 246) = a at *
  generalize sinSmall256 (T % 2 ^ 246 / 2) = g at *
  have b2 : 2 * high256 g g ≤ 2 ^ 235 := by omega
  generalize 2 * high256 g g = b at *
  have h1 := high256_le (A := s) b2
  have h2 := high256_le (A := c) b2
  have h3 := high256_le (A := s) a1
  have h4 := high256_le (A := c) a1
  refine ⟨a1, b2, ?_, ?_, ?_, ?_, c1, c2, s2⟩ <;> omega

theorem trigPart256_near (t : IsTrig sn cs) {h : K} (u : Unit 256 h) {T : Nat} (ht : T < 26 * 2 ^ 251) :
    (-(37 * h) ≤ val h (trigPart256 T).1 - sn (val h T) / 4 ∧ val h (trigPart256 T).1 - sn (val h T) / 4 ≤ 37 * h) ∧
    (-(37 * h) ≤ val h (trigPart256 T).2 - cs (val h T) / 4 ∧ val h (trigPart256 T).2 - cs (val h T) / 4 ≤ 37 * h) := by
  have o := u.one
  have hp := u.pos
  have hs := u.small
  have ts : T = T / 2 ^ 251 * 2 ^ 251 + T / 2 ^ 246 % 32 * 2 ^ 246 + T % 2 ^ 246 := by omega
  have df := trig_differences256 ht
  have tb := tables256_near t u (show T / 2 ^ 251 < 26 by omega) (show T / 2 ^ 246 % 32 < 32 by omega)
  have u1 : T % 2 ^ 246 ≤ 2 ^ 246 := by omega
  have a := (sinSmall256_near t u u1).2
  have b := versine256_near t u u1
  have vt : val h T = (((T / 2 ^ 251 : Nat) : Int) * (2 : K) ^ (-5 : Int) + ((T / 2 ^ 246 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int)) + val h (T % 2 ^ 246) := by
    have c5 : (2 : K) ^ (-5 : Int) = 2 ^ 251 * h := by rw [show (-5 : Int) = -(5 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    have c10 : (2 : K) ^ (-10 : Int) = 2 ^ 246 * h := by rw [show (-10 : Int) = -(10 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    rw [c5, c10]
    conv => lhs; rw [ts]
    rw [val_add, val_add, val_mul, val_mul, cast_nat_pow, cast_nat_pow]
    unfold val; grind
  rw [vt, t.addS _ (val h (T % 2 ^ 246)), t.addC _ (val h (T % 2 ^ 246))]
  have x0 := val_nonneg u (T % 2 ^ 246)
  have x1 := val_mono u u1
  have x1 : val h (T % 2 ^ 246) ≤ 1 / 1024 := by unfold val at x1 ⊢; rw [cast_nat_pow] at x1; grind
  have us := trig_unit t (((T / 2 ^ 251 : Nat) : Int) * (2 : K) ^ (-5 : Int) + ((T / 2 ^ 246 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int))
  have sx := sin_small t x0 (by grind)
  have sh := sin_small t (y := val h (T % 2 ^ 246) / 2) (by grind) (by grind)
  have cx := cos_half t (val h (T % 2 ^ 246))
  have sq := mul_bound (a := sn (val h (T % 2 ^ 246) / 2)) (b := sn (val h (T % 2 ^ 246) / 2)) (A := 1 / 2048) (B := 1 / 2048) (by grind) (by grind) (by grind) (by grind)
  have sq0 := square_nonneg (sn (val h (T % 2 ^ 246) / 2))
  unfold trigPart256
  dsimp only at df ⊢
  obtain ⟨-, -, d1, d2, d3, -, d4, d5, d6⟩ := df
  generalize sinSmall256 (T % 2 ^ 246) = A at *
  generalize 2 * high256 (sinSmall256 (T % 2 ^ 246 / 2)) (sinSmall256 (T % 2 ^ 246 / 2)) = B at *
  generalize pairS256 (T / 2 ^ 251) (T / 2 ^ 246 % 32) = S at *
  generalize pairC256 (T / 2 ^ 251) (T / 2 ^ 246 % 32) = C at *
  have n1 := high256_near u S B
  have n2 := high256_near u C A
  have n3 := high256_near u C B
  have n4 := high256_near u S A
  rw [val_add, val_sub h d1, val_sub h (show high256 S A ≤ C - high256 C B by omega), val_sub h (show high256 C B ≤ C by omega)]
  generalize sn (((T / 2 ^ 251 : Nat) : Int) * (2 : K) ^ (-5 : Int) + ((T / 2 ^ 246 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int)) = s at *
  generalize cs (((T / 2 ^ 251 : Nat) : Int) * (2 : K) ^ (-5 : Int) + ((T / 2 ^ 246 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int)) = c at *
  generalize sn (val h (T % 2 ^ 246) / 2) * sn (val h (T % 2 ^ 246) / 2) = g at *
  generalize sn (val h (T % 2 ^ 246)) = p at *
  generalize cs (val h (T % 2 ^ 246)) = q at *
  generalize val h (high256 S B) = z1 at *
  generalize val h (high256 C A) = z2 at *
  generalize val h (high256 C B) = z3 at *
  generalize val h (high256 S A) = z4 at *
  generalize val h (T % 2 ^ 246) = x at *
  generalize val h S = S at *
  generalize val h C = C at *
  generalize val h A = A at *
  generalize val h B = B at *
  clear vt ts d1 d2 d3 d4 d5 d6 u1 ht
  -- each product near its own
  have near : ∀ {X Y x y e f : K}, -e ≤ X - x / 4 → X - x / 4 ≤ e → -f ≤ Y - y → Y - y ≤ f → -1 ≤ x → x ≤ 1 → -(1 / 512) ≤ Y → Y ≤ 1 / 512 →
      -(e / 512 + f / 4) ≤ X * Y - x * y / 4 ∧ X * Y - x * y / 4 ≤ e / 512 + f / 4 := by
    intro X Y x y e f a1 a2 b1 b2 c1 c2 d1 d2
    have m1 := mul_bound a1 a2 d1 d2
    have m2 := mul_bound (a := x) (b := Y - y) (A := 1) (B := f) c1 c2 b1 b2
    constructor <;> grind
  have B1 : -(1 / 512) ≤ B ∧ B ≤ 1 / 512 := by constructor <;> grind
  have A1 : -(1 / 512) ≤ A ∧ A ≤ 1 / 512 := by constructor <;> grind
  have q1 := near (X := S) (Y := B) (x := s) (y := 1 - q) (e := 16 * h) (f := 15 * h) tb.1.1 (by grind) b.1 b.2 us.1.1 us.1.2 B1.1 B1.2
  have q2 := near (X := C) (Y := A) (x := c) (y := p) (e := 8 * h) (f := 10 * h) tb.2.1 tb.2.2 a.1 a.2 us.2.1 us.2.2 A1.1 A1.2
  have q3 := near (X := C) (Y := B) (x := c) (y := 1 - q) (e := 8 * h) (f := 15 * h) tb.2.1 tb.2.2 b.1 b.2 us.2.1 us.2.2 B1.1 B1.2
  have q4 := near (X := S) (Y := A) (x := s) (y := p) (e := 16 * h) (f := 10 * h) tb.1.1 (by grind) a.1 a.2 us.1.1 us.1.2 A1.1 A1.2
  clear sx sh cx sq sq0 a b us x0 x1 near A1 B1 o hs
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := tb
  rw [show s * (1 - q) / 4 = s / 4 - s * q / 4 by grind] at q1
  rw [show c * (1 - q) / 4 = c / 4 - c * q / 4 by grind] at q3
  rw [show (s * q + c * p) / 4 = s * q / 4 + c * p / 4 by grind, show (c * q - s * p) / 4 = c * q / 4 - s * p / 4 by grind]
  generalize S * B = m1 at *
  generalize C * A = m2 at *
  generalize C * B = m3 at *
  generalize S * A = m4 at *
  generalize s * q / 4 = f1 at *
  generalize c * p / 4 = f2 at *
  generalize c * q / 4 = f3 at *
  generalize s * p / 4 = f4 at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-! ### Quarter turns -/

/-- pi/2, as in the table -/
def tableP320 : K := (((2 * quarter320 : Nat) : Int) : K) * 2 ^ (-320 : Int)

theorem table_turn256 (t : IsTrig sn cs) {h : K} (u : Unit 256 h) : IsTurn sn cs h tableP320 := by
  have b := both_sound t (by omega) tableTurn256
  rw [show ((((2 * quarter320 : Nat) : Int)) : K) * 2 ^ (-320 : Int) = tableP320 from rfl] at b
  have o := u.one
  have hp := u.pos
  have e : (2 : K) ^ 278 * (h / 4194304) = 1 := by grind
  have p := pow_pos (K := K) 278
  rw [show ((2 ^ 278 - 1 : Int)) = 2 ^ 278 - 1 by rfl, Ring.intCast_sub, Ring.intCast_add, Ring.intCast_neg, Ring.intCast_one, cast_pow] at b
  have s1 : -(h / 4194304) ≤ sn tableP320 - 1 := le_of_mul p (by grind)
  have s2 : sn tableP320 - 1 ≤ h / 4194304 := le_of_mul p (by grind)
  have c1 : -(h / 4194304) ≤ cs tableP320 := le_of_mul p (by grind)
  have c2 : cs tableP320 ≤ h / 4194304 := le_of_mul p (by grind)
  exact ⟨⟨s1, s2⟩, c1, c2⟩

theorem quarters256_near {h : K} (u : Unit 256 h) {V : Nat} (lv : V < 2 ^ 276) {k T : Nat} {b : Bool} (r : quarters256 V = (k, b, T)) :
    k ≤ 2 ^ 20 ∧ -h ≤ val h V - (((k : Int) : K) * tableP320 + if b then -val h T else val h T) ∧
    val h V - (((k : Int) : K) * tableP320 + if b then -val h T else val h T) ≤ 0 := by
  unfold quarters256 at r
  dsimp only at r
  have kl : (V / 2 ^ 216 * 0xa2f9836e4e441529 + 2 ^ 103) / 2 ^ 104 ≤ 2 ^ 20 := by omega
  generalize (V / 2 ^ 216 * 0xa2f9836e4e441529 + 2 ^ 103) / 2 ^ 104 = n at *
  have o := u.one
  have p := pow_pos (K := K) 64
  have tl : ((n : Int) : K) * tableP320 * 2 ^ 64 = val h (2 * n * quarter320) := by
    have c : (2 : K) ^ (-320 : Int) * 2 ^ (64 : Nat) = h := by
      have a : (2 : K) ^ (-320 : Int) * 2 ^ (64 : Nat) = 2 ^ (-(256 : Nat) : Int) := by
        rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; rfl
      have b : (2 : K) ^ (-(256 : Nat) : Int) * 2 ^ 256 = 1 := by rw [Field.zpow_neg_natCast]; grind
      rw [a]; grind
    unfold tableP320 val
    rw [show 2 * n * quarter320 = n * (2 * quarter320) by rw [Nat.mul_comm 2 n, Nat.mul_assoc], Int.natCast_mul n, Ring.intCast_mul, ← c]; grind
  have a := val_mono u (Nat.div_mul_le_self (2 * n * quarter320) (2 ^ 64))
  have b := val_mono u (show 2 * n * quarter320 ≤ (2 * n * quarter320 / 2 ^ 64 + 1) * 2 ^ 64 by omega)
  generalize 2 * n * quarter320 / 2 ^ 64 = H at *
  rw [← tl, val_mul, cast_nat_pow] at a b
  rw [val_add, val_one] at b
  have a := le_of_mul p a
  have b := le_of_mul p b
  split at r
  · next g =>
    cases r
    refine ⟨kl, ?_⟩
    rw [val_sub h g]; simp only [Bool.false_eq_true, ite_false]; constructor <;> grind
  · next g =>
    cases r
    refine ⟨kl, ?_⟩
    rw [val_sub h (show V ≤ H by omega)]; simp only [ite_true]; constructor <;> grind

/-! ### sin x and cos x -/

theorem trig256_near (t : IsTrig sn cs) {x : Ball} {p : Int} {z : Ball × Ball} (r : trig256 x p = some z) :
    Holds (sn ((x.m : K) * 2 ^ x.e)) z.1 ∧ Holds (cs ((x.m : K) * 2 ^ x.e)) z.2 := by
  unfold trig256 at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨-, -, m0, lm, -, -, lx, -⟩ := g
  have u := unit_of (K := K) (n := 256) (by decide)
  generalize (2 : K) ^ (-(256 : Nat) : Int) = h at u
  have o := u.one
  have hp := u.pos
  have hs := u.small
  dsimp only at r
  split at r
  case isFalse => cases r
  next ht =>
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
  have sq := shift_near (K := K) x.m.natAbs (x.e + 256)
  generalize shift x.m.natAbs (x.e + 256) = V at *
  rcases hq : quarters256 V with ⟨k, b, T⟩
  rw [hq] at r ht
  dsimp only at r ht
  obtain ⟨kl, d1, d2⟩ := quarters256_near u lv hq
  have pn := trigPart256_near t u ht
  generalize trigPart256 T = P at *
  cases r
  -- the middle without its sign
  have ax : ((x.m.natAbs : Int) : K) * 2 ^ (x.e + 256) * h = ((x.m.natAbs : Int) : K) * 2 ^ x.e := by
    rw [Field.zpow_add two_ne, show ((2 : K) ^ (256 : Int)) = 2 ^ (256 : Nat) from Field.zpow_natCast 2 256]; grind
  have s1 := OrderedRing.mul_le_mul_of_nonneg_right sq.1 (Std.le_of_lt hp)
  have s2 := OrderedRing.mul_le_mul_of_nonneg_right sq.2 (Std.le_of_lt hp)
  rw [ax] at s1 s2
  rw [show ((V : Int) : K) * h = val h V from rfl] at s1
  rw [show (((V : Int) : K) + 1) * h = val h V + h by unfold val; grind] at s2
  have tn := turned_near t u (table_turn256 t u) kl (if b then -val h T else val h T)
  have na := near_angle t (x := ((k : Int) : K) * tableP320 + if b then -val h T else val h T) (y := ((x.m.natAbs : Int) : K) * 2 ^ x.e) (t := h)
    (by grind) (by grind) (by grind)
  clear d1 d2 s1 s2 ax sq hq
  have w : ∀ n : Int, (n : K) * 2 ^ (-254 : Int) = 4 * ((n : K) * h) := by
    intro n
    have c : (2 : K) ^ (-254 : Int) = 4 * h := by rw [show (-254 : Int) = -(254 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    rw [c]; grind
  -- what the balls say
  have ball : ∀ (m : Int) (v : K), -(224 * h) ≤ 4 * ((m : K) * h) - v → 4 * ((m : K) * h) - v ≤ 224 * h → Holds v { m := m, r := 56, e := -254 } := by
    intro m v a b
    unfold Holds
    dsimp only
    rw [w, w, Ring.intCast_sub, Ring.intCast_add, show (((56 : Nat) : Int) : K) = 56 from Ring.intCast_ofNat 56]
    constructor <;> grind
  have both : let r := turned k (if b then -(P.1 : Int) else P.1) P.2
      (-(224 * h) ≤ 4 * ((r.1 : K) * h) - sn (((x.m.natAbs : Int) : K) * 2 ^ x.e) ∧ 4 * ((r.1 : K) * h) - sn (((x.m.natAbs : Int) : K) * 2 ^ x.e) ≤ 224 * h) ∧
      (-(224 * h) ≤ 4 * ((r.2 : K) * h) - cs (((x.m.natAbs : Int) : K) * 2 ^ x.e) ∧ 4 * ((r.2 : K) * h) - cs (((x.m.natAbs : Int) : K) * 2 ^ x.e) ≤ 224 * h) := by
    have q1 : (((if b then -(P.1 : Int) else (P.1 : Int)) : Int) : K) * h = if b then -val h P.1 else val h P.1 := by
      split
      · rw [Ring.intCast_neg]; unfold val; grind
      · rfl
    have q2 : ((P.2 : Int) : K) * h = val h P.2 := rfl
    have q3 : sn (if b then -val h T else val h T) = if b then -sn (val h T) else sn (val h T) := by split <;> first | exact t.odd _ | rfl
    have q4 : cs (if b then -val h T else val h T) = cs (val h T) := by split <;> first | exact t.even _ | rfl
    have q5 : -(4 * (37 * h)) ≤ 4 * (if b then -val h P.1 else val h P.1) - (if b then -sn (val h T) else sn (val h T)) ∧
        4 * (if b then -val h P.1 else val h P.1) - (if b then -sn (val h T) else sn (val h T)) ≤ 4 * (37 * h) := by
      split <;> constructor <;> grind
    rw [q3, q4] at tn
    rw [← q1] at q5
    rw [← q2] at pn
    have r := turned_ball (four_times pn.2) (E := 4 * (37 * h)) q5 tn na
    exact ⟨widen r.1 (by grind), widen r.2 (by grind)⟩
  dsimp only at both
  generalize turned k (if b then -(P.1 : Int) else P.1) P.2 = r at *
  dsimp only
  by_cases n : x.m < 0
  · simp only [n, ite_true]
    rw [show (x.m.natAbs : Int) = -x.m by omega, Ring.intCast_neg, show -(x.m : K) * 2 ^ x.e = -((x.m : K) * 2 ^ x.e) by grind, t.odd, t.even] at both
    refine ⟨ball _ _ ?_ ?_, ball _ _ both.2.1 both.2.2⟩ <;> rw [Ring.intCast_neg] <;> grind
  · simp only [n, ite_false]
    rw [show (x.m.natAbs : Int) = x.m by omega] at both
    exact ⟨ball _ _ both.1.1 both.1.2, ball _ _ both.2.1 both.2.2⟩

theorem any_trig_near (t : IsTrig sn cs) {x : Ball} {p : Int} {z : Ball × Ball} (r : anyTrig x p = some z) :
    Holds (sn ((x.m : K) * 2 ^ x.e)) z.1 ∧ Holds (cs ((x.m : K) * 2 ^ x.e)) z.2 := by
  unfold anyTrig at r
  split at r
  · next y hy => cases r; exact trig_near t hy
  · exact trig256_near t r

theorem sinCos_sound (t : IsTrig sn cs) {x : K} {a : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) {c : Ball × Ball}
    (r : sinCos a p = .ok c) : Holds (sn x) c.1 ∧ Holds (cs x) c.2 := by
  unfold sinCos at r
  split at r
  · next z hz =>
    split at r
    · cases r
    next r1 =>
    obtain ⟨y, hy, r⟩ := bind_ok r
    obtain ⟨d, hd, r⟩ := bind_ok r
    have n := any_trig_near t hz
    exact trigRest_sound t r1 hx ⟨round_sound n.1 hy, round_sound n.2 hd⟩ r
  · exact sinCosLong_sound t hp hx r

theorem sin_sound (t : IsTrig sn cs) {x : K} {a c : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) (r : sin a p = .ok c) : Holds (sn x) c := by
  obtain ⟨z, hz, r⟩ := bind_ok r
  have := add_sound (sinCos_sound t hp hx hz).1 (lit_sound 0) r
  rwa [Ring.intCast_zero, show sn x + 0 = sn x by grind] at this

theorem cos_sound (t : IsTrig sn cs) {x : K} {a c : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) (r : cos a p = .ok c) : Holds (cs x) c := by
  obtain ⟨z, hz, r⟩ := bind_ok r
  have := add_sound (sinCos_sound t hp hx hz).2 (lit_sound 0) r
  rwa [Ring.intCast_zero, show cs x + 0 = cs x by grind] at this

end

/-! ### 256 bits are enough -/

/-- The numbers of `trigPart256` t, for t < 26/32. That no difference is negative is `trig_differences256` and `alternate_fits`. -/
theorem trig_fits256 {T : Nat} (ht : T < 26 * 2 ^ 251) : (trigPart256 T).1 < 2 ^ 256 ∧ (trigPart256 T).2 < 2 ^ 256 := by
  have d := trig_differences256 ht
  unfold trigPart256
  dsimp only at d ⊢
  omega

end Edoxa.Ball
