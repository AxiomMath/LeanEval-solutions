module

public import LeanEval.Ore.Sporadic.LyR3.Prog

/-!
# Ly: an element `t37` of order 37 with a normaliser witness `x37 t37 x37⁻¹ = t37^21`

Words in the corpus generators `a, b` (letters `1, 2, -2 = b⁻¹`), cut into chunks and multiplied by `Prog`; from the
AtlasRep maximal subgroup containing the Sylow-37 normaliser (`numerics/spor-cyclic/ly/`).  Checked in the
packed `F₅^111` layer.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.Wit37

open CFSG.LeanEval.Ore.LyR3.Prog CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CertificateChecks.KernelSporSch.LyBSF
open CFSG.KD.OrdLy CFSG.KS.SporSch.LyM CertificateChecks.KernelSporSch.LyBS

@[expose] noncomputable def prog : List Op :=
  [.word [1],
   .word [2],
   .mul 0 1,
   .mul 2 1,
   .mul 2 3,
   .mul 2 4,
   .mul 5 2,
   .pow 6 3,
   .pow 5 7,
   .pow 8 66,
   .mul 8 0,
   .mul 10 9,
   .mul 4 2,
   .pow 12 15,
   .pow 13 66,
   .mul 13 7,
   .mul 15 14,
   .mul 11 16,
   .pow 17 3,
   .mul 0 18,
   .pow 19 20,
   .mul 20 17,
   .mul 21 17,
   .mul 21 22,
   .mul 21 23,
   .mul 24 23,
   .mul 21 25,
   .pow 26 3,
   .mul 27 17,
   .mul 28 17,
   .mul 28 29,
   .mul 28 30,
   .pow 28 3,
   .pow 29 5,
   .mul 32 33,
   .pow 34 5,
   .mul 35 17,
   .mul 36 34,
   .pow 31 8,
   .pow 28 29,
   .mul 28 38,
   .mul 40 39,
   .mul 37 41,
   .mul 42 41,
   .mul 42 43,
   .mul 42 44,
   .mul 45 42,
   .mul 42 42,
   .pow 47 8,
   .mul 48 46,
   .mul 49 47,
   .mul 11 50,
   .pow 51 9,
   .pow 50 8,
   .mul 52 50,
   .mul 54 52,
   .mul 55 53,
   .mul 52 50]

@[expose] noncomputable def chk (R : List Nat) : Bool :=
  Nat.beq (mul (R.getD 57 ONE) (R.getD 56 ONE))
    (mul (powR 5 12 1332 111 8 L H CM RM ONE (R.getD 56 ONE) 21) (R.getD 57 ONE)) &&
  Nat.beq (powR 5 12 1332 111 8 L H CM RM ONE (R.getD 56 ONE) 37) ONE &&
  Bool.not (Nat.beq (R.getD 56 ONE) ONE)

theorem chk_ok : chk (runP prog) = true := by decide +kernel

@[irreducible] noncomputable def t37 : J := (runG prog).getD 56 1
@[irreducible] noncomputable def x37 : J := (runG prog).getD 57 1

theorem order_t37 : orderOf t37 = 37 := by
  unfold t37
  haveI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have h := chk_ok
  unfold chk at h
  simp only [Bool.and_eq_true] at h
  exact orderOf_eq_prime (pow_one_of_beq prog 37 h.1.2) (ne_one_of_beq prog h.2)

theorem conj_t37 : x37 * t37 * x37⁻¹ = t37 ^ 21 := by
  have h := chk_ok
  unfold chk at h
  simp only [Bool.and_eq_true] at h
  unfold t37 x37
  have e := mulpow_of_beq prog (i := 57) (j := 56) 21 h.1.1
  rw [mul_inv_eq_iff_eq_mul]
  exact e

end CFSG.LeanEval.Ore.LyR3.Wit37
