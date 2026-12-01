module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Defs
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Away
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

set_option maxSynthPendingDepth 3

/-!
# A closed immersion into `Proj K[X]` is a homeomorphism onto some `V₊(J)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.Hartshorne.Embed

attribute [local instance] MvPolynomial.gradedAlgebra

open PN

theorem exists_homeo_of_isClosedImmersion {K : Type u} [Field K] {n : ℕ} {Y : Scheme.{u}}
    (φ : Y ⟶ Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading K n))
    [IsClosedImmersion φ] :
    ∃ J : Ideal (S K (n + 1)), J.IsHomogeneous (grading K (n + 1)) ∧ J ≠ ⊤ ∧
      ∃ e : Y ≃ₜ ↥(projZeroLocus K (n + 1) J), ∀ y : Y, (e y).1 = φ.base y := by
  have hemb : Topology.IsClosedEmbedding φ.base := φ.isClosedEmbedding
  set T : Set (Pn K (n + 1)) := Set.range φ.base with hT
  have hTc : IsClosed T := hemb.isClosed_range
  let J : Ideal (S K (n + 1)) :=
    (ProjectiveSpectrum.vanishingIdeal T).toIdeal ⊓ irr K (n + 1)
  have hirr : ∀ x : Pn K (n + 1), ¬ irr K (n + 1) ≤ x.asHomogeneousIdeal.toIdeal :=
    fun x => x.not_irrelevant_le
  have hZ : projZeroLocus K (n + 1) J = T := by
    ext x
    simp only [projZeroLocus, ProjectiveSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    constructor
    · intro hx
      have hx' : (ProjectiveSpectrum.vanishingIdeal T).toIdeal ⊓ irr K (n + 1) ≤
          x.asHomogeneousIdeal.toIdeal := hx
      have hprime := x.isPrime
      rcases (Ideal.IsPrime.inf_le hprime).1 hx' with h | h
      · have : x ∈ ProjectiveSpectrum.zeroLocus (grading K (n + 1))
            ((ProjectiveSpectrum.vanishingIdeal T : HomogeneousIdeal _) : Set _) := h
        rw [ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure, hTc.closure_eq] at this
        exact this
      · exact absurd h (hirr x)
    · rintro hx
      show (ProjectiveSpectrum.vanishingIdeal T).toIdeal ⊓ irr K (n + 1) ≤
          x.asHomogeneousIdeal.toIdeal
      refine inf_le_of_left_le ?_
      intro f hf
      exact (ProjectiveSpectrum.mem_vanishingIdeal T f).1 hf x hx
  refine ⟨J, ?_, ?_, ?_⟩
  · exact (ProjectiveSpectrum.vanishingIdeal T).isHomogeneous.inf
      (HomogeneousIdeal.irrelevant (grading K (n + 1))).isHomogeneous
  · intro h
    have : (1 : S K (n + 1)) ∈ irr K (n + 1) := by
      have : (1 : S K (n + 1)) ∈ J := h ▸ Submodule.mem_top
      exact this.2
    have h2 : (1 : S K (n + 1)) ∈ HomogeneousIdeal.irrelevant (grading K (n + 1)) := this
    rw [HomogeneousIdeal.mem_irrelevant_iff] at h2
    simp [DirectSum.one_def] at h2
  · let e0 : Y ≃ₜ T := hemb.isEmbedding.toHomeomorph
    exact ⟨e0.trans (Homeomorph.setCongr hZ.symm), fun y => rfl⟩

end KLOS.Bertini.Hartshorne.Embed

end
