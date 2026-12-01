module

public import LeanEval.Ore.Lie.GLFactor.SiegelPolys
public import LeanEval.Ore.Lie.GLFactor.Statements
public import LeanEval.Ore.Lie.GLCore.Exceptions

/-!
# `glf_siegel_transv`: transvections are `D C⁻¹` with `D ~ C` Siegel-regular on both sides
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial GLCore

lemma rank_eq_zero_imp {n : ℕ} {K : Type} [Field K] {M : Matrix (Fin n) (Fin n) K}
    (h : M.rank = 0) : M = 0 := by
  have h1 : LinearMap.range M.mulVecLin = ⊥ := by
    rw [Matrix.rank] at h; exact Submodule.finrank_eq_zero.1 h
  ext i j
  have h2 : M *ᵥ Pi.single j 1 = 0 := by
    have : M.mulVecLin (Pi.single j 1) ∈ LinearMap.range M.mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [h1] at this; simpa using this
  have := congrFun h2 i
  simpa [Matrix.mulVec_single_one] using this

lemma det_one_add_vecMulVec'' {n : ℕ} {K : Type} [Field K] (x y : Fin n → K) :
    (1 + vecMulVec x y).det = 1 + y ⬝ᵥ x := by
  rw [vecMulVec_eq (Fin 1), det_one_add_replicateCol_mul_replicateRow]

theorem glf_siegel_transv (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : 4 ≤ Nat.card K ∨ (Nat.card K = 3 ∧ 4 ≤ n) ∨ (Nat.card K = 2 ∧ 6 ≤ n))
    (A : Matrix.SpecialLinearGroup (Fin n) K)
    (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (htr : ∃ (u v : Fin n → K), vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1) :
    ∃ D C : GL (Fin n) K, IsConj D C ∧ GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K) ∧
      GLF.SiegelRegular (D : Matrix (Fin n) (Fin n) K)ᵀ ∧
      (A : Matrix (Fin n) (Fin n) K) = D * C⁻¹ := by
  obtain ⟨u, v, huv⟩ := htr
  obtain ⟨f, hfm, hdeg, h0, hirr, hcop⟩ : ∃ f : K[X], GoodPoly n f := by
    rcases hq with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact exists_poly_big h n (by omega)
    · exact exists_poly_q3 h n h'
    · exact exists_poly_q2 h n h'
  have hAe : (A : Matrix (Fin n) (Fin n) K) = 1 + vecMulVec u v := by
    rw [huv]; abel
  have hvu : v ⬝ᵥ u = 0 := by
    have := A.2
    rw [hAe, det_one_add_vecMulVec''] at this
    linear_combination this
  have hsq : ((A : Matrix (Fin n) (Fin n) K) - 1) * ((A : Matrix (Fin n) (Fin n) K) - 1) = 0 := by
    rw [← huv, Matrix.mul_vecMulVec, Matrix.vecMulVec_mulVec, hvu]
    simp
  have hrank : ((A : Matrix (Fin n) (Fin n) K) - 1).rank = 1 := by
    have h1 : ((A : Matrix (Fin n) (Fin n) K) - 1).rank ≤ 1 := by
      rw [← huv]; exact Matrix.rank_vecMulVec_le u v
    have h2 : ((A : Matrix (Fin n) (Fin n) K) - 1).rank ≠ 0 := fun h0 => by
      apply hA 1
      rw [one_smul]
      exact sub_eq_zero.1 (rank_eq_zero_imp h0)
    omega
  have hcf := cycFact_transvection_gen hfm hdeg h0 hirr (Or.inr hn) (A : Matrix (Fin n) (Fin n) K)
    hrank hsq
  have hdetA : IsUnit (A : Matrix (Fin n) (Fin n) K).det := by rw [A.2]; exact isUnit_one
  obtain ⟨s, g, hs, hAs⟩ := cycFact_conj_form hdetA hcf
  have hreg := siegelReg_of_coprime hs h0 hcop
  refine ⟨s, g * s * g⁻¹, isConj_iff.2 ⟨g, rfl⟩, hreg, siegelRegular_transpose hs hreg, hAs⟩

end CFSG.LeanEval.Ore
