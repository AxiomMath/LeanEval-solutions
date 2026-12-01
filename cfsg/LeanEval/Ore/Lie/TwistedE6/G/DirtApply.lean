module

public import LeanEval.Ore.Lie.TwistedE6.G.DirtMat

/-!
# ²E₆ propagation: the simple root operators acting on coordinates

`(E_i u)(w) = u(s_i w)` if `wt w i = 1` else `0`, and `(F_i u)(w) = u(s_i w)` if `wt w i = -1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
  MinData.Valid

variable {k : Type} [Field k]

theorem sRefl_eq_iff (i : Fin (Tag.rank .E6)) (a w : Fin e6Data.d) :
    e6Data_valid.sRefl i a = w ↔ a = e6Data_valid.sRefl i w := by
  constructor
  · rintro rfl; rw [e6Data_valid.sRefl_sRefl]
  · rintro rfl; rw [e6Data_valid.sRefl_sRefl]

theorem rootOp_pos_apply (i : Fin (Tag.rank .E6)) (u : Fin e6Data.d →₀ k) (w : Fin e6Data.d) :
    e6Data.rootOp k (Pi.single i 1) u w =
      if e6Data.wt w i = 1 then u (e6Data_valid.sRefl i w) else 0 := by
  rw [e6Data_valid.rootOp_single]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single a c =>
    have e : (Finsupp.single a c : Fin e6Data.d →₀ k) = c • Finsupp.single a 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, e6Data_valid.toEnd_simpleE_single, Finsupp.smul_apply, Finsupp.smul_apply]
    by_cases h1 : e6Data.wt w i = 1
    · rw [if_pos h1]
      by_cases h2 : e6Data.wt a i = -1
      · rw [if_pos h2]
        simp only [Finsupp.single_apply, sRefl_eq_iff i a w]
      · rw [if_neg h2]
        have : a ≠ e6Data_valid.sRefl i w := by
          rintro rfl
          apply h2
          rw [e6Data_valid.wt_sRefl_self, h1]
        simp [Finsupp.single_apply, this]
    · rw [if_neg h1]
      by_cases h2 : e6Data.wt a i = -1
      · rw [if_pos h2]
        have : e6Data_valid.sRefl i a ≠ w := by
          rintro rfl
          apply h1
          rw [e6Data_valid.wt_sRefl_self, h2]; rfl
        simp [Finsupp.single_apply, this]
      · rw [if_neg h2]; simp

theorem rootOp_neg_apply (i : Fin (Tag.rank .E6)) (u : Fin e6Data.d →₀ k) (w : Fin e6Data.d) :
    e6Data.rootOp k (-Pi.single i 1) u w =
      if e6Data.wt w i = -1 then u (e6Data_valid.sRefl i w) else 0 := by
  rw [e6Data_valid.rootOp_neg_single]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg]; split_ifs <;> simp
  | single a c =>
    have e : (Finsupp.single a c : Fin e6Data.d →₀ k) = c • Finsupp.single a 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, e6Data_valid.toEnd_simpleF_single, Finsupp.smul_apply, Finsupp.smul_apply]
    by_cases h1 : e6Data.wt w i = -1
    · rw [if_pos h1]
      by_cases h2 : e6Data.wt a i = 1
      · rw [if_pos h2]
        simp only [Finsupp.single_apply, sRefl_eq_iff i a w]
      · rw [if_neg h2]
        have : a ≠ e6Data_valid.sRefl i w := by
          rintro rfl
          apply h2
          rw [e6Data_valid.wt_sRefl_self, h1]; rfl
        simp [Finsupp.single_apply, this]
    · rw [if_neg h1]
      by_cases h2 : e6Data.wt a i = 1
      · rw [if_pos h2]
        have : e6Data_valid.sRefl i a ≠ w := by
          rintro rfl
          apply h1
          rw [e6Data_valid.wt_sRefl_self, h2]
        simp [Finsupp.single_apply, this]
      · rw [if_neg h2]; simp

end CFSG.LeanEval.Ore.TwistedE6Core
