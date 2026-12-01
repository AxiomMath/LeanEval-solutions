module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Basic

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for `curveJoined_of_prime`: `Spec` of a finitely generated domain
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV

/-- A morphism between spectra is `Spec` of its induced ring map. -/
theorem spec_map_eq {A B : CommRingCat.{u}} (f : Spec A ⟶ Spec B) :
    Spec.map ((Scheme.ΓSpecIso B).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso A).hom) = f := by
  simp
  rw [← Category.assoc, ← Scheme.toSpecΓ_naturality]
  simp

variable {k : Type u} [Field k]

/-- `Spec` of a finitely generated `k`-domain is a variety over `k`. -/
theorem isVariety_spec (A : Type u) [CommRing A] [Algebra k A] [IsDomain A]
    [Algebra.FiniteType k A] :
    IsVariety k (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  have : IsIntegral (Spec (CommRingCat.of A)) := inferInstance
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr ‹Algebra.FiniteType k A›)
  exact {}

theorem topologicalKrullDim_spec (A : Type u) [CommRing A] :
    topologicalKrullDim (Spec (CommRingCat.of A)) = ringKrullDim A := by
  exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A

end KLOS.AV

end
