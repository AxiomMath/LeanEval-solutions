module

public import Mathlib

/-!
# Point stabilisers for finite subgroups of `PGL_d(K)`

A non-trivial finite subgroup `X ≤ PGL_d(K)` acts non-trivially on the projective space
`ℙ K (Fin d → K)` (which has `≤ |K|^d` points), hence has a proper subgroup (a point stabiliser)
of index `≤ |K|^d`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.IsoCount

open scoped LinearAlgebra.Projectivization MatrixGroups

/-- Choosing a representative vector is injective on the projective space `ℙ K (Fin d → K)`. -/
theorem rep_injective (d : ℕ) (K : Type) [Field K] :
    Function.Injective (fun p : ℙ K (Fin d → K) => p.rep) := fun p q h => by
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]
  simp only at h
  congr 1

/-- The projective space `ℙ K (Fin d → K)` over a finite field has at most `|K|^d` points. -/
theorem card_projectivization_le (d : ℕ) (K : Type) [Field K] [Fintype K] :
    Nat.card (ℙ K (Fin d → K)) ≤ Fintype.card K ^ d := by
  classical
  have hinj := rep_injective d K
  calc Nat.card (ℙ K (Fin d → K)) ≤ Nat.card (Fin d → K) := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card K ^ d := by simp [Nat.card_eq_fintype_card]

/-- A non-trivial subgroup of `PGL_d(K)` has a proper subgroup of index `≤ |K|^d`. -/
theorem exists_proper_index_le_card_pow {X : Type*} [Group X] [Finite X] [Nontrivial X]
    (d : ℕ) (K : Type) [Field K] [Fintype K] (f : X →* PGL(d, K)) (hf : Function.Injective f) :
    ∃ H : Subgroup X, H ≠ ⊤ ∧ H.index ≤ Fintype.card K ^ d := by
  classical
  letI : MulAction X (ℙ K (Fin d → K)) := MulAction.compHom _ f
  obtain ⟨x, hx⟩ := exists_ne (1 : X)
  have hmove : ∃ p : ℙ K (Fin d → K), x • p ≠ p := by
    by_contra h
    push Not at h
    apply hx
    apply hf
    rw [map_one]
    obtain ⟨g, hg⟩ := Matrix.ProjGenLinGroup.mk_surjective (f x)
    have hcen : g ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin d) K) := by
      rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
      set F : (Fin d → K) →ₗ[K] (Fin d → K) := Matrix.toLin' g.val with hF
      obtain ⟨a, ha⟩ := F.exists_eq_smul_id_of_forall_notLinearIndependent fun v => by
        by_cases hv : v = 0
        · simp [hv, linearIndependent_fin2]
        · have h1 := h (Projectivization.mk K v hv)
          have h2 : (f x) • Projectivization.mk K v hv = Projectivization.mk K v hv := h1
          rw [← hg] at h2
          simp only [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff'] at h2
          simpa [LinearIndependent.pair_iff' hv, hF, Units.smul_def] using h2
      refine ⟨a, ?_⟩
      have : LinearMap.toMatrix' F = g.val := by simp [hF]
      have h3 : a • (1 : Module.End K (Fin d → K)) = algebraMap K _ a :=
        (Algebra.algebraMap_eq_smul_one a).symm
      rw [← this, ha, h3]
      exact (LinearMap.toMatrix'_algebraMap a).symm
    rw [← hg]
    exact (QuotientGroup.eq_one_iff _).2 hcen
  obtain ⟨p, hp⟩ := hmove
  refine ⟨MulAction.stabilizer X p, ?_, ?_⟩
  · intro htop
    apply hp
    have : x ∈ MulAction.stabilizer X p := by rw [htop]; trivial
    exact this
  · rw [MulAction.index_stabilizer]
    haveI : Finite (ℙ K (Fin d → K)) := Finite.of_injective _ (rep_injective d K)
    refine (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans ?_
    rw [Set.ncard_univ]
    exact card_projectivization_le d K

end NikolovSegal.MS.PSL.IsoCount
