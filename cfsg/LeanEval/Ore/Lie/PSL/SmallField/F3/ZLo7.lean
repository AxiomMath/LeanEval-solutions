module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZLo6

/-!
Choice of `u` for `split_exists3_four_lo`, and the vector-level conclusion.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

open scoped Classical in
theorem split_vec3_four_lo (hK : Fintype.card K = 3) (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K)
    (hA : GoodZ A) (c0 r0 : Fin (2 + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0)
    (hrk : (A - 1).rank ≤ 2) :
    ∃ u l : Fin (2 + 2) → K, l ⬝ᵥ u = 1 ∧ r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ c0 = 1 ∧
      (A - 1) *ᵥ u ≠ 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧
      (∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0) ∧
      ((∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
        ∀ s t : K, s • dlt A u l x1 + t • dlt A u l x2 = 0 → s = 0 ∧ t = 0) ∨
        (2 = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dlt A u l x = 0)) ∧
      ((∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
        ∀ s t : K, s • dltP A u l x1 + t • dltP A u l x2 = 0 → s = 0 ∧ t = 0) ∨
        (2 = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dltP A u l x = 0)) := by
  obtain ⟨hr1, hr2⟩ := rank_ge_two_of_good 2 le_rfl A hA
  have hdet : A.det = 1 := hA.1
  have hI2r : (A - 1).rank = 2 := le_antisymm hrk hr1
  have hkerM := finrank_ker_mulVec (A - 1)
  have hK2 : finrank K (LinearMap.ker (A - 1).mulVecLin) = 2 := by omega
  have hI2 : finrank K (LinearMap.range (A - 1).mulVecLin) = 2 := by
    simpa [Matrix.rank] using hI2r
  have hkerP := finrank_ker_mulVec (A + 1)
  set Z := LinearMap.ker (A + 1).mulVecLin with hZ
  have hZmem : ∀ z, z ∈ Z ↔ (A + 1) *ᵥ z = 0 := fun z => by
    rw [hZ, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  obtain ⟨S3, hS3d, hS3⟩ := exists_S3 hK A hK2 hI2 c0 hc
  set I := LinearMap.range (A - 1).mulVecLin with hIdef
  set Kr := LinearMap.ker (A - 1).mulVecLin with hKrdef
  have hKrmem : ∀ x, x ∈ Kr ↔ (A - 1) *ᵥ x = 0 := fun x => by
    rw [hKrdef, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hspan2 : ∀ a b : Fin (2 + 2) → K, finrank K (Submodule.span K ({a, b} : Set (Fin (2 + 2) → K))) ≤ 2 := by
    intro a b
    have := finrank_span_le_card (R := K) ({a, b} : Set (Fin (2 + 2) → K))
    refine this.trans ?_
    simpa using Finset.card_le_two
  have hspan1 : ∀ a : Fin (2 + 2) → K, finrank K (Submodule.span K ({a} : Set (Fin (2 + 2) → K))) ≤ 1 := by
    intro a
    simpa using finrank_span_le_card (R := K) ({a} : Set (Fin (2 + 2) → K))
  -- the `K ≤ span` obstruction
  have hKS : ∀ u : Fin (2 + 2) → K, Kr ≤ Submodule.span K ({(A - 1) *ᵥ u, u - c0} : Set (Fin (2 + 2) → K)) →
      (A - 1) *ᵥ u ∈ Kr ∧ (A - 1) *ᵥ (u - c0) = 0 := by
    intro u hle
    have heq := Submodule.eq_of_le_of_finrank_le hle (by have := hspan2 ((A - 1) *ᵥ u) (u - c0); omega)
    have h1 : (A - 1) *ᵥ u ∈ Submodule.span K ({(A - 1) *ᵥ u, u - c0} : Set (Fin (2 + 2) → K)) :=
      Submodule.subset_span (by simp)
    have h2 : u - c0 ∈ Submodule.span K ({(A - 1) *ᵥ u, u - c0} : Set (Fin (2 + 2) → K)) :=
      Submodule.subset_span (by simp)
    rw [← heq] at h1 h2
    exact ⟨h1, (hKrmem _).1 h2⟩
  have hZI : ∀ z, (A + 1) *ᵥ z = 0 → z ∈ I := fun z hz =>
    ⟨z, by rw [Matrix.mulVecLin_apply, mulVec_z hK A z hz]⟩
  have hρ : (A + 1).rank = 2 ∨ (A + 1).rank = 3 ∨ (A + 1).rank = 4 := by omega
  rcases hρ with hρ | hρ | hρ
  · -- rank (A + 1) = 2
    have hZd : finrank K Z = 2 := by omega
    have hkerA : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      exact Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; exact one_ne_zero) hx
    have hS4d : finrank K ((LinearMap.range (A + 1).mulVecLin).comap A.mulVecLin) ≤ 2 := by
      have := finrank_comap_le_aux A.mulVecLin (LinearMap.range (A + 1).mulVecLin)
      rw [hkerA, finrank_bot] at this
      have h2 : finrank K (LinearMap.range (A + 1).mulVecLin) = 2 := by simpa [Matrix.rank] using hρ
      omega
    obtain ⟨u, hu0, hu1, hu2k, hu3', hS4', -⟩ := exists_u_avoid4 hK r0 hr I Kr S3
      ((LinearMap.range (A + 1).mulVecLin).comap A.mulVecLin) (∅ : Finset (Fin (2 + 2) → K)) 2 2 3 2 0
      hI2.le hK2.le hS3d hS4d (by simp) (by norm_num)
    have hMu : (A - 1) *ᵥ u ≠ 0 := fun h => hu2k ((hKrmem u).2 h)
    obtain ⟨hu3, hu4⟩ := hS3 u hu3' hu1 hMu
    obtain ⟨z0, hz0⟩ : ∃ z : Z, z ≠ 0 := by
      exact (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := Z)).1 (by omega)
    have hu5 : ¬ Kr ≤ Submodule.span K ({(A - 1) *ᵥ u, u - c0} : Set (Fin (2 + 2) → K)) := by
      intro hle
      obtain ⟨hmem, -⟩ := hKS u hle
      exact no_eigen_pair hK A hdet hI2r z0.1 ((A - 1) *ᵥ u) (fun h => hz0 (Subtype.ext h))
        ((hZmem _).1 z0.2) hMu ((hKrmem _).1 hmem) ⟨u, rfl⟩
    obtain ⟨z, hzZ, hzS⟩ : ∃ z ∈ Z, z ∉ Submodule.span K ({(A - 1) *ᵥ u} : Set (Fin (2 + 2) → K)) := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (show Z ≤ Submodule.span K ({(A - 1) *ᵥ u} : Set (Fin (2 + 2) → K)) from h)
      have := hspan1 ((A - 1) *ᵥ u)
      omega
    obtain ⟨l, h1, h3, h4, h5, h6, hM, hP⟩ := finish_lo hK A hI2r c0 r0 u hu0 hu1 hMu hu3 hu4 hu5
      (Or.inr (Or.inr ⟨hρ, ⟨z, (hZmem z).1 hzZ, hZI z ((hZmem z).1 hzZ), hzS⟩, fun y hy => hS4' ⟨y, by
        rw [Matrix.mulVecLin_apply]; exact hy⟩⟩))
    exact ⟨u, l, h1, hu0, h3, h4, h5, h6, hM, hP⟩
  · -- rank (A + 1) = 3
    have hZd : finrank K Z = 1 := by omega
    have hS4d : finrank K (Z.comap (A - 1).mulVecLin) ≤ 3 := by
      have := finrank_comap_le_aux (A - 1).mulVecLin Z
      rw [← hKrdef] at this
      omega
    obtain ⟨u, hu0, hu1, hu2k, hu3', hS4', -⟩ := exists_u_avoid4 hK r0 hr I Kr S3
      (Z.comap (A - 1).mulVecLin) (∅ : Finset (Fin (2 + 2) → K)) 2 2 3 3 0
      hI2.le hK2.le hS3d hS4d (by simp) (by norm_num)
    have hMu : (A - 1) *ᵥ u ≠ 0 := fun h => hu2k ((hKrmem u).2 h)
    obtain ⟨hu3, hu4⟩ := hS3 u hu3' hu1 hMu
    obtain ⟨z0, hz0⟩ : ∃ z : Z, z ≠ 0 := by
      exact (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := Z)).1 (by omega)
    have hu5 : ¬ Kr ≤ Submodule.span K ({(A - 1) *ᵥ u, u - c0} : Set (Fin (2 + 2) → K)) := by
      intro hle
      obtain ⟨hmem, -⟩ := hKS u hle
      exact no_eigen_pair hK A hdet hI2r z0.1 ((A - 1) *ᵥ u) (fun h => hz0 (Subtype.ext h))
        ((hZmem _).1 z0.2) hMu ((hKrmem _).1 hmem) ⟨u, rfl⟩
    have hzS : z0.1 ∉ Submodule.span K ({(A - 1) *ᵥ u} : Set (Fin (2 + 2) → K)) := by
      intro hmem
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hmem
      have hs0 : s ≠ 0 := by
        rintro rfl
        apply hz0; apply Subtype.ext; rw [← hs, zero_smul]; rfl
      apply hS4'
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      have : (A - 1) *ᵥ u = s⁻¹ • z0.1 := by rw [← hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      rw [this]; exact Z.smul_mem _ z0.2
    obtain ⟨l, h1, h3, h4, h5, h6, hM, hP⟩ := finish_lo hK A hI2r c0 r0 u hu0 hu1 hMu hu3 hu4 hu5
      (Or.inr (Or.inl ⟨hρ, z0.1, (hZmem _).1 z0.2, hZI _ ((hZmem _).1 z0.2), hzS⟩))
    exact ⟨u, l, h1, hu0, h3, h4, h5, h6, hM, hP⟩
  · -- rank (A + 1) = 4
    set E : Finset (Fin (2 + 2) → K) := Finset.univ.filter
      (fun x => (A - 1).mulVecLin x = (A - 1).mulVecLin c0) with hEdef
    have hE : E.card ≤ 9 := by
      have := card_fiber_le (A - 1).mulVecLin ((A - 1).mulVecLin c0)
      rw [hK, hK2] at this
      simpa [hEdef] using this
    obtain ⟨u, hu0, hu1, hu2k, hu3', -, hE'⟩ := exists_u_avoid4 hK r0 hr I Kr S3 ⊥ E 2 2 3 0 9
      hI2.le hK2.le hS3d (by simp) hE (by norm_num)
    have hMu : (A - 1) *ᵥ u ≠ 0 := fun h => hu2k ((hKrmem u).2 h)
    obtain ⟨hu3, hu4⟩ := hS3 u hu3' hu1 hMu
    have hu5 : ¬ Kr ≤ Submodule.span K ({(A - 1) *ᵥ u, u - c0} : Set (Fin (2 + 2) → K)) := by
      intro hle
      obtain ⟨-, h⟩ := hKS u hle
      apply hE'
      rw [mulVec_sub] at h
      have h' : (A - 1).mulVecLin u = (A - 1).mulVecLin c0 := by
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]; exact sub_eq_zero.1 h
      rw [hEdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h'⟩
    obtain ⟨l, h1, h3, h4, h5, h6, hM, hP⟩ := finish_lo hK A hI2r c0 r0 u hu0 hu1 hMu hu3 hu4 hu5
      (Or.inl (by omega))
    exact ⟨u, l, h1, hu0, h3, h4, h5, h6, hM, hP⟩

end CFSG.LeanEval.Ore.F3
