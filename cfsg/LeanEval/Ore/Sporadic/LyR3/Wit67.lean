module

public import LeanEval.Ore.Sporadic.LyR3.Prog

/-!
# Ly: an element `t67` of order 67 with a normaliser witness `x67 t67 x67⁻¹ = t67^27`

Words in the corpus generators `a, b` (letters `1, 2, -2 = b⁻¹`), cut into chunks and multiplied by `Prog`; from the
AtlasRep maximal subgroup containing the Sylow-67 normaliser (`numerics/spor-cyclic/ly/`).  Checked in the
packed `F₅^111` layer.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.Wit67

open CFSG.LeanEval.Ore.LyR3.Prog CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CertificateChecks.KernelSporSch.LyBSF
open CFSG.KD.OrdLy CFSG.KS.SporSch.LyM CertificateChecks.KernelSporSch.LyBS

@[expose] noncomputable def prog : List Op :=
  [.word (decW 64 183644451989077900916741851629843161738),
   .word (decW 64 215514242762110571744855943765612339746),
   .word (decW 64 90808447578302946017410357926960441480),
   .word (decW 64 22702107492192256641974512966057660692),
   .word (decW 64 91822225994538705779878204248551408709),
   .word (decW 64 45404214984398751863074185172153078865),
   .word (decW 64 181492237206565360052674560198912936074),
   .word (decW 64 215514242762110571744855943765612339746),
   .word (decW 64 53878560690527642936213985941403084936),
   .word (decW 64 108026154666174751376070554179825345162),
   .word (decW 64 107757121381055285876161469391374992660),
   .word (decW 64 26939280345263821468106992970701542468),
   .word (decW 64 91805411816550571232870400100617438481),
   .word (decW 64 183644503243395438816340099357981348164),
   .word (decW 64 183610825685613103937814225558377736354),
   .word (decW 64 45902705908275285616435200050308719240),
   .word (decW 64 107757121381072079632650835568705964194),
   .word (decW 64 26939280345263821468106992970701542468),
   .word (decW 64 108026148228869353480203039717386896657),
   .word (decW 64 53878560690527642949792953155185624340),
   .word (decW 64 183610823633101142465740800201234876962),
   .word (decW 64 45902705908275285616435200050308719240),
   .word (decW 64 183644451860795903324737262545021733026),
   .word (decW 64 27006537057182567454518879883830634658),
   .word (decW 64 22951352954137642808217603585695043909),
   .word (decW 64 90808429968769026567898051864230642769),
   .word (decW 64 22702107492192256641974512966057660692),
   .word (decW 44 98004530974372106240869445),
   .mul 0 1,
   .mul 28 2,
   .mul 29 3,
   .mul 30 4,
   .mul 31 5,
   .mul 32 6,
   .mul 33 7,
   .mul 34 8,
   .mul 35 9,
   .mul 36 10,
   .mul 37 11,
   .mul 38 12,
   .mul 39 13,
   .mul 40 14,
   .mul 41 15,
   .mul 42 16,
   .mul 43 17,
   .mul 44 18,
   .mul 45 19,
   .mul 46 20,
   .mul 47 21,
   .mul 48 22,
   .mul 49 23,
   .mul 50 24,
   .mul 51 25,
   .mul 52 26,
   .mul 53 27,
   .word (decW 64 183644451989077900916741851629843161738),
   .word (decW 64 215514242762110571744855943765612339746),
   .word (decW 64 90808447578302946017410357926960441480),
   .word (decW 64 22702107492192256641974512966057660692),
   .word (decW 64 91822225994538705779878204248551408709),
   .word (decW 64 45404214984398751863074185172153078865),
   .word (decW 64 181492237206565360052674560198912936074),
   .word (decW 64 215514242762110571744855943765612339746),
   .word (decW 64 53878560690527642936213985941403084936),
   .word (decW 64 108026154666174751376070554179825345162),
   .word (decW 64 107757121381055285876161469391374992660),
   .word (decW 64 26939280345263821468106992970701542468),
   .word (decW 64 91805411816550571232870400100617438481),
   .word (decW 54 102765199070983205673625919230276),
   .mul 55 56,
   .mul 69 57,
   .mul 70 58,
   .mul 71 59,
   .mul 72 60,
   .mul 73 61,
   .mul 74 62,
   .mul 75 63,
   .mul 76 64,
   .mul 77 65,
   .mul 78 66,
   .mul 79 67,
   .mul 80 68]

@[expose] noncomputable def chk (R : List Nat) : Bool :=
  Nat.beq (mul (R.getD 81 ONE) (R.getD 54 ONE))
    (mul (powR 5 12 1332 111 8 L H CM RM ONE (R.getD 54 ONE) 27) (R.getD 81 ONE)) &&
  Nat.beq (powR 5 12 1332 111 8 L H CM RM ONE (R.getD 54 ONE) 67) ONE &&
  Bool.not (Nat.beq (R.getD 54 ONE) ONE)

theorem chk_ok : chk (runP prog) = true := by decide +kernel

@[irreducible] noncomputable def t67 : J := (runG prog).getD 54 1
@[irreducible] noncomputable def x67 : J := (runG prog).getD 81 1

theorem order_t67 : orderOf t67 = 67 := by
  unfold t67
  haveI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have h := chk_ok
  unfold chk at h
  simp only [Bool.and_eq_true] at h
  exact orderOf_eq_prime (pow_one_of_beq prog 67 h.1.2) (ne_one_of_beq prog h.2)

theorem conj_t67 : x67 * t67 * x67⁻¹ = t67 ^ 27 := by
  have h := chk_ok
  unfold chk at h
  simp only [Bool.and_eq_true] at h
  unfold t67 x67
  have e := mulpow_of_beq prog (i := 81) (j := 54) 27 h.1.1
  rw [mul_inv_eq_iff_eq_mul]
  exact e

end CFSG.LeanEval.Ore.LyR3.Wit67
