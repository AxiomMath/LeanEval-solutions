module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Extend.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Valuative criterion for points of an abelian scheme over a model

For a proper `𝒜 → Spec R`, a `K'`-point extends to the DVR `R_p` (`p` of height one).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open KLOS.Neron.Spec (PtsAt ptsHom)

universe u

namespace KLOS.MordellWeil.Weak.Extend

variable {K' : Type u} [Field K'] (R : Subalgebra ℤ K') [IsModel R]
  (p : Ideal R) [p.IsPrime]

/-- Valuative criterion for a proper morphism, in the form needed for `extend_point`. -/
theorem exists_lift_of_isProper {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
    (hp : p.height = 1) (w : Spec (.of K') ⟶ X)
    (hw : w ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K'))) :
    ∃ l : Spec (.of (localRing R p)) ⟶ X,
      l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (localRing R p))) ∧
      Spec.map (CommRingCat.ofHom (algebraMap (localRing R p) K')) ≫ l = w := by
  haveI := isDVR_localRing R p hp
  haveI : ValuationRing (localRing R p) := inferInstance
  let S : ValuativeCommSq f :=
    { R := localRing R p
      K := K'
      i₁ := w
      i₂ := Spec.map (CommRingCat.ofHom (algebraMap R (localRing R p)))
      commSq := ⟨by
        rw [hw, ← Spec.map_comp]
        rfl⟩ }
  have h : ValuativeCriterion.Existence f :=
    (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper f) :
      (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) f).1.1.1.existence
  obtain ⟨⟨l, h1, h2⟩⟩ := h S
  exact ⟨l, h2, h1⟩

end KLOS.MordellWeil.Weak.Extend

end
