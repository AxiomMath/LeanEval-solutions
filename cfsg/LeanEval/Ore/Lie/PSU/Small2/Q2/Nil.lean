module

public import LeanEval.Ore.Lie.PSU.Small2.Q2.NumCyc
public import LeanEval.Ore.Lie.PSU.Small2.Defs

/-!
Square-zero matrices of size three: rank bound and an adapted basis.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q2

open Matrix Module

variable {K : Type*} [Field K]

theorem rank_eq_zero_imp {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : M.rank = 0) : M = 0 := by
  have h0 : LinearMap.range M.mulVecLin = ⊥ := by
    rw [← Submodule.finrank_eq_zero]; exact h
  ext i j
  have : M.mulVecLin (Pi.single j 1) = 0 := by
    have := LinearMap.range_eq_bot.1 h0
    exact congrFun (congrArg DFunLike.coe this) _
  have := congrFun this i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using this

theorem finrank_ker_ge_two (N : Matrix (Fin 3) (Fin 3) K) (h : N * N = 0) :
    2 ≤ finrank K (LinearMap.ker N.mulVecLin) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  simp only [finrank_fin_fun] at h1
  have hle : LinearMap.range N.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec]
  have := Submodule.finrank_mono hle
  omega

theorem rank_le_one_of_sq (N : Matrix (Fin 3) (Fin 3) K) (h : N * N = 0) : N.rank ≤ 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  simp only [finrank_fin_fun] at h1
  have := finrank_ker_ge_two N h
  rw [Matrix.rank]
  omega

theorem isTransv_of_sq (M : Matrix (Fin 3) (Fin 3) K) (h : (M - 1) * (M - 1) = 0) (hM : M ≠ 1) :
    CFSG.LeanEval.Ore.SUn.Small2.IsTransv M := by
  refine ⟨?_, h⟩
  have h1 := rank_le_one_of_sq _ h
  have h2 : (M - 1).rank ≠ 0 := fun h0 => hM (sub_eq_zero.1 (rank_eq_zero_imp _ h0))
  omega

/-- a basis adapted to a nonzero square-zero `3 × 3` matrix -/
theorem nil_basis (N : Matrix (Fin 3) (Fin 3) K) (h : N * N = 0) (h0 : N ≠ 0) :
    ∃ P : Matrix (Fin 3) (Fin 3) K, IsUnit P.det ∧
      N * P = P * !![0, 0, 0; 1, 0, 0; 0, 0, 0] := by
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → K, N *ᵥ x ≠ 0 := by
    by_contra hno
    push Not at hno
    apply h0
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [hno, Matrix.zero_mulVec]
  set u := N *ᵥ x with hu
  have hNu : N *ᵥ u = 0 := by rw [hu, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  set Ker : Submodule K (Fin 3 → K) := LinearMap.ker N.mulVecLin with hKer
  have hKdim : 2 ≤ finrank K Ker := finrank_ker_ge_two N h
  have huK : u ∈ Ker := by rw [hKer, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hNu
  obtain ⟨w, hwK, hwu⟩ : ∃ w ∈ Ker, w ∉ Submodule.span K {u} := by
    by_contra hno
    push Not at hno
    have hle : Ker ≤ Submodule.span K {u} := fun w hw => hno w hw
    have := Submodule.finrank_mono hle
    have h3 : finrank K (Submodule.span K {u}) ≤ 1 := by
      simpa using finrank_span_le_card (R := K) ({u} : Set (Fin 3 → K))
    omega
  have hNw : N *ᵥ w = 0 := by
    have := hwK; rwa [hKer, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  -- independence of x, u, w
  have hind : ∀ a b c : K, a • x + b • u + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c habc
    have h1 : N *ᵥ (a • x + b • u + c • w) = 0 := by rw [habc, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hNu, hNw, ← hu] at h1
    simp only [smul_zero, add_zero] at h1
    have ha : a = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hx
    subst ha
    simp only [zero_smul, zero_add] at habc
    have hc : c = 0 := by
      by_contra hc
      apply hwu
      rw [Submodule.mem_span_singleton]
      refine ⟨-(c⁻¹ * b), ?_⟩
      have this : c • w = -(b • u) := eq_neg_of_add_eq_zero_right habc
      calc (-(c⁻¹ * b)) • u = -((c⁻¹ * b) • u) := neg_smul _ _
        _ = c⁻¹ • -(b • u) := by rw [smul_neg, smul_smul]
        _ = c⁻¹ • (c • w) := by rw [this]
        _ = w := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    subst hc
    simp only [zero_smul, add_zero] at habc
    have hb : b = 0 := by
      rcases smul_eq_zero.1 habc with h | h
      · exact h
      · exact absurd h hx
    exact ⟨rfl, hb, rfl⟩
  set P : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => (![x, u, w] j) i with hP
  have hPv : ∀ v : Fin 3 → K, P *ᵥ v = v 0 • x + v 1 • u + v 2 • w := by
    intro v; ext i
    simp [hP, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  have hunit : IsUnit P.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit,
      Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • x + g 1 • u + g 2 • w = 0 := by
      have : (∑ j, g j • P.col j) = 0 := hg
      ext k
      have := congrFun this k
      simpa [hP, Fin.sum_univ_three, Matrix.col] using this
    obtain ⟨h0', h1', h2'⟩ := hind _ _ _ hg'
    fin_cases i <;> assumption
  refine ⟨P, hunit, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  fin_cases j
  · simp [hPv, Matrix.mulVec_single_one, hu]
  · simp [hPv, Matrix.mulVec_single_one, hNu]
  · simp [hPv, Matrix.mulVec_single_one, hNw]

end CFSG.LeanEval.Ore.SUn.Small2.Q2
