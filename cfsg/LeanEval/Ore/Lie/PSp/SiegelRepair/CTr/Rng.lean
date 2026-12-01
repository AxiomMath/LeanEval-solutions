module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Serv

/-!
# A symmetric matrix whose image lies on a line is `γ v vᵀ`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

lemma eq_vv_of_range {C : Matrix (Fin n) (Fin n) K} (hCs : Cᵀ = C) {v : Fin n → K} (hv : v ≠ 0)
    (h : ∀ ζ : Fin n → K, ¬ Mn v (C *ᵥ ζ)) : ∃ γ : K, C = γ • vecMulVec v v := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv
  simp only [Pi.zero_apply] at hi0
  have key : ∀ j k, v i0 * C j k = v j * C i0 k := by
    intro j k
    have := h (Pi.single k 1)
    simp only [Mn, not_exists, not_not] at this
    have e := this i0 j
    simp [Matrix.mulVec_single_one] at e
    linear_combination e
  have sym : ∀ j k, C j k = C k j := fun j k => by
    have := congrFun₂ hCs k j
    simpa [Matrix.transpose_apply] using this
  refine ⟨C i0 i0 / (v i0 * v i0), ?_⟩
  ext j k
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  have h1 := key j k
  have h2 := key k i0
  have h3 : C i0 k = v k * C i0 i0 / v i0 := by
    have := key k i0
    rw [sym k i0] at this
    field_simp
    linear_combination this
  field_simp
  rw [h3] at h1
  field_simp at h1
  linear_combination h1

end CFSG.LeanEval.Ore
