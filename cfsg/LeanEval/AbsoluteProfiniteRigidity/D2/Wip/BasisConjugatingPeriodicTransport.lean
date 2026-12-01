module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BasisConjugatingAperiodicity

@[expose] public section

namespace Submission.FreeGroupPeripheralProjection

/-- Transport the classification through an explicit free-basis equivalence.
This is the interface for the actual commutator-subgroup grid basis. -/
theorem isConj_basis_zpow_of_conjugating_equiv
    {ι G : Type*} [Nonempty ι] [Group G]
    (e : FreeGroup ι ≃* G) (σ : Equiv ι ι) (φ : MulAut G)
    (hφ : ∀ i, IsConj (φ (e (FreeGroup.of i))) (e (FreeGroup.of (σ i))))
    (hσ : ∀ S : Finset ι, S.map σ.toEmbedding = S → S.card ≤ 1)
    (x : G) (hx : IsConj (φ x) x) :
    ∃ i : ι, ∃ n : ℤ, IsConj x ((e (FreeGroup.of i)) ^ n) := by
  let ψ : MulAut (FreeGroup ι) := (e.trans φ).trans e.symm
  have hψ (i : ι) : IsConj (ψ (FreeGroup.of i)) (FreeGroup.of (σ i)) := by
    simpa [ψ] using e.symm.toMonoidHom.map_isConj (hφ i)
  have hx' : IsConj (ψ (e.symm x)) (e.symm x) := by
    simpa [ψ] using e.symm.toMonoidHom.map_isConj hx
  obtain ⟨i, n, hn⟩ := isConj_generator_zpow_of_basis_conjugating σ ψ hψ hσ (e.symm x) hx'
  exact ⟨i, n, by simpa using e.toMonoidHom.map_isConj hn⟩

end Submission.FreeGroupPeripheralProjection
