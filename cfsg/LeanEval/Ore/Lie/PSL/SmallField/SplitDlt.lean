module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitVec
public import LeanEval.Ore.Lie.PSL.SmallField.SplitLin

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix Module

universe u

variable {K : Type u} [Field K] [Fintype K]

/-- the functional `x ↦ l ⬝ᵥ x` as a linear map -/
@[expose] def dotLin {n : ℕ} (l : Fin n → K) : (Fin n → K) →ₗ[K] K where
  toFun x := l ⬝ᵥ x
  map_add' := dotProduct_add l
  map_smul' c x := by simp [dotProduct_smul]

/-- `dlt` as a linear map -/
@[expose] def dltLin {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (u l : Fin n → K) :
    (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun x := dlt A u l x
  map_add' x y := by
    simp only [dlt, Matrix.mulVec_add, dotProduct_add, add_smul]
    abel
  map_smul' c x := by
    simp only [dlt, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
      smul_sub, smul_smul]

theorem finrank_dot_ker {n : ℕ} (l u : Fin n → K) (hlu : l ⬝ᵥ u = 1) :
    finrank K (LinearMap.ker (dotLin l)) + 1 = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (dotLin l)
  have hr : LinearMap.range (dotLin l) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨c • u, by simp [dotLin, dotProduct_smul, hlu]⟩
  rw [hr, finrank_top] at h
  simp only [finrank_self, finrank_fin_fun] at h
  omega

theorem exists_two_dlt_core (hK : Fintype.card K = 2) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (u l : Fin n → K) (hlu : l ⬝ᵥ u = 1)
    (hN : finrank K (LinearMap.ker (dotLin l) ⊓ LinearMap.ker (dltLin A u l) :
      Submodule K (Fin n → K)) + 3 ≤ n) :
    ∃ x1 x2 : Fin n → K, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧ dlt A u l x1 ≠ 0 ∧ dlt A u l x2 ≠ 0 ∧
      dlt A u l x1 ≠ dlt A u l x2 := by
  set H := LinearMap.ker (dotLin l) with hH
  have hHdim : finrank K H + 1 = n := finrank_dot_ker l u hlu
  have hN4 := finrank_le_map_add_inf_ker (dltLin A u l) H
  have hW : 2 ≤ finrank K (H.map (dltLin A u l)) := by omega
  obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := exists_two_nonzero hK _ hW
  obtain ⟨x1, hx1, rfl⟩ := ha
  obtain ⟨x2, hx2, rfl⟩ := hb
  exact ⟨x1, x2, hx1, hx2, ha0, hb0, hab⟩

theorem exists_two_dlt (hK : Fintype.card K = 2) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (u l : Fin n → K) (hlu : l ⬝ᵥ u = 1) (hn : 4 ≤ n)
    (hκ : finrank K (LinearMap.ker (A - 1).mulVecLin ⊓ LinearMap.ker (dotLin l) :
      Submodule K (Fin n → K)) + 4 ≤ n) :
    ∃ x1 x2 : Fin n → K, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧ dlt A u l x1 ≠ 0 ∧ dlt A u l x2 ≠ 0 ∧
      dlt A u l x1 ≠ dlt A u l x2 := by
  set H := LinearMap.ker (dotLin l) with hH
  set M := (A - 1).mulVecLin with hM
  set w : Fin n → K := u + (A - 1) *ᵥ u with hw
  set N : Submodule K (Fin n → K) := H ⊓ LinearMap.ker (dltLin A u l) with hN
  have hN1 := finrank_le_map_add_inf_ker M N
  have hmap : N.map M ≤ Submodule.span K {w} := by
    rintro _ ⟨x, hx, rfl⟩
    have hx2 : dlt A u l x = 0 := hx.2
    rw [dlt] at hx2
    have h3 : (A - 1) *ᵥ x = (l ⬝ᵥ ((A - 1) *ᵥ x)) • w := sub_eq_zero.1 hx2
    rw [Submodule.mem_span_singleton]
    exact ⟨l ⬝ᵥ ((A - 1) *ᵥ x), h3.symm⟩
  have hspan : finrank K (Submodule.span K {w}) ≤ 1 := by
    simpa using finrank_span_le_card (R := K) ({w} : Set (Fin n → K))
  have hN2 : finrank K (N.map M) ≤ 1 := (Submodule.finrank_mono hmap).trans hspan
  have hN3 : finrank K (N ⊓ LinearMap.ker M : Submodule K (Fin n → K)) ≤
      finrank K (LinearMap.ker M ⊓ H : Submodule K (Fin n → K)) := by
    apply Submodule.finrank_mono
    intro x hx
    exact ⟨hx.2, hx.1.1⟩
  have hker : finrank K (LinearMap.ker M ⊓ H : Submodule K (Fin n → K)) =
      finrank K (LinearMap.ker M ⊓ LinearMap.ker (dotLin l) : Submodule K (Fin n → K)) := rfl
  refine exists_two_dlt_core hK A u l hlu ?_
  have e : finrank K (LinearMap.ker (dotLin l) ⊓ LinearMap.ker (dltLin A u l) :
      Submodule K (Fin n → K)) = finrank K N := rfl
  rw [e]
  omega

end CFSG.LeanEval.Ore.F2
