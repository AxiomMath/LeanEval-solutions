module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZLo2
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitKer
public import LeanEval.Ore.Lie.PSL.SmallField.F3.Consist
public import LeanEval.Ore.Lie.PSL.SmallField.SplitAux

/-!
`finish_lo`: from a good vector `u` build the functional `l` and the whole `split_vec3` conclusion
(for `rank (A - 1) = 2`, `n = 4`).
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem eq_span_pair_of_finrank_two {n : ℕ} (I : Submodule K (Fin n → K)) (hI : finrank K I = 2)
    (a z : Fin n → K) (ha : a ∈ I) (hz : z ∈ I) (ha0 : a ≠ 0)
    (hza : z ∉ Submodule.span K ({a} : Set (Fin n → K))) :
    Submodule.span K ({a, z} : Set (Fin n → K)) = I := by
  have hle : Submodule.span K ({a, z} : Set (Fin n → K)) ≤ I := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | hx
    · exact ha
    · rw [Set.mem_singleton_iff.1 hx]; exact hz
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hspan : Submodule.span K ({a, z} : Set (Fin n → K)) =
      Submodule.span K ({a} : Set (Fin n → K)) ⊔ Submodule.span K ({z} : Set (Fin n → K)) := by
    rw [← Submodule.span_union]
    congr 1
  rw [hspan, Submodule.finrank_sup_span_singleton hza, finrank_span_singleton ha0, hI]

theorem finish_lo (hK : Fintype.card K = 3) (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K)
    (hI2 : (A - 1).rank = 2) (c0 r0 u : Fin (2 + 2) → K)
    (hu0 : r0 ⬝ᵥ u = 1) (hu1 : u ∉ LinearMap.range (A - 1).mulVecLin) (hu2 : (A - 1) *ᵥ u ≠ 0)
    (hu3 : c0 ∈ LinearMap.range (A - 1).mulVecLin →
      c0 ∉ Submodule.span K ({(A - 1) *ᵥ u} : Set (Fin (2 + 2) → K)))
    (hu4 : c0 ∉ LinearMap.range (A - 1).mulVecLin →
      c0 ∉ LinearMap.range (A - 1).mulVecLin ⊔ Submodule.span K ({u} : Set (Fin (2 + 2) → K)))
    (hu5 : ¬ LinearMap.ker (A - 1).mulVecLin ≤
      Submodule.span K ({(A - 1) *ᵥ u, u - c0} : Set (Fin (2 + 2) → K)))
    (hP : 4 ≤ (A + 1).rank ∨
      ((A + 1).rank = 3 ∧ ∃ z, (A + 1) *ᵥ z = 0 ∧ z ∈ LinearMap.range (A - 1).mulVecLin ∧
        z ∉ Submodule.span K ({(A - 1) *ᵥ u} : Set (Fin (2 + 2) → K))) ∨
      ((A + 1).rank = 2 ∧ (∃ z, (A + 1) *ᵥ z = 0 ∧ z ∈ LinearMap.range (A - 1).mulVecLin ∧
        z ∉ Submodule.span K ({(A - 1) *ᵥ u} : Set (Fin (2 + 2) → K))) ∧
        ∀ y, (A + 1) *ᵥ y ≠ A *ᵥ u)) :
    ∃ l : Fin (2 + 2) → K, l ⬝ᵥ u = 1 ∧ l ⬝ᵥ c0 = 1 ∧
      (A - 1) *ᵥ u ≠ 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧
      (∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0) ∧
      ((∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
        ∀ s t : K, s • dlt A u l x1 + t • dlt A u l x2 = 0 → s = 0 ∧ t = 0) ∨
        (2 = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dlt A u l x = 0)) ∧
      ((∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
        ∀ s t : K, s • dltP A u l x1 + t • dltP A u l x2 = 0 → s = 0 ∧ t = 0) ∨
        (2 = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dltP A u l x = 0)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero3 hK
  obtain ⟨φ, p1, p2, p3, ⟨b, hbI, hb⟩, ⟨k, hkK, hk⟩⟩ := exists_l_lo (F := K)
    (V := Fin (2 + 2) → K) h2 (A - 1).mulVecLin (by simpa [Matrix.rank] using hI2) u c0 hu1
    (by exact hu2) (by exact hu3) (by exact hu4) (by exact hu5)
  obtain ⟨l, hl⟩ := dual_eq_dot φ
  have p2' : l ⬝ᵥ ((A - 1) *ᵥ u) = 0 := by rw [← hl]; exact p2
  rw [hl] at p1 p3
  clear p2
  have hbl : l ⬝ᵥ b ≠ 0 := by rwa [hl] at hb
  have hkl : l ⬝ᵥ k ≠ 0 := by rwa [hl] at hk
  have hkM : (A - 1) *ᵥ k = 0 := LinearMap.mem_ker.1 hkK
  have hAu : A *ᵥ u = u + (A - 1) *ᵥ u := by rw [sub_mulVec, one_mulVec]; abel
  have hz : ∀ z ∈ LinearMap.range (A - 1).mulVecLin,
      z ∉ Submodule.span K ({(A - 1) *ᵥ u} : Set (Fin (2 + 2) → K)) → l ⬝ᵥ z ≠ 0 := by
    intro z hzI hza hlz
    have haI : (A - 1) *ᵥ u ∈ LinearMap.range (A - 1).mulVecLin := ⟨u, Matrix.mulVecLin_apply _ _⟩
    have := eq_span_pair_of_finrank_two _ (by simpa [Matrix.rank] using hI2) _ z haI hzI hu2 hza
    rw [← this] at hbI
    obtain ⟨s, t, rfl⟩ := mem_span2.1 hbI
    apply hbl
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, p2', hlz]; simp
  have hV2 : ∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0 := by
    obtain ⟨w, hw⟩ := hbI
    simp only [Matrix.mulVecLin_apply] at hw
    refine ⟨w - (l ⬝ᵥ w) • u, ?_, ?_⟩
    · rw [dotProduct_sub, dotProduct_smul, p1]; simp
    · rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, p2', hw]; simpa using hbl
  refine ⟨l, p1, p3, hu2, p2', hV2, Or.inl ?_, ?_⟩
  · refine hM_of_case A u l p1 (Or.inr (Or.inr ⟨hI2, ⟨k, hkM, hkl⟩, ?_⟩))
    intro y hy
    apply hu1
    refine ⟨y - u, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [mulVec_sub, hy, hAu]; abel
  · refine Or.inl (hP_of_case A u l p1 ?_)
    rcases hP with h | ⟨h3, z, hz0, hzI, hzS⟩ | ⟨h3, ⟨z, hz0, hzI, hzS⟩, hy⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h3, z, hz0, hz z hzI hzS⟩)
    · exact Or.inr (Or.inr ⟨h3, ⟨z, hz0, hz z hzI hzS⟩, hy⟩)

end CFSG.LeanEval.Ore.F3
