module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

set_option maxSynthPendingDepth 3

/-!
# Proper quasi-affine schemes over a field are finite

Part of the Bertini decomposition. A scheme that is proper and quasi-affine over a field is
finite over it; this follows from Zariski's Main Theorem.

## Main results
* `KLOS.Ji.GFD.finite_of_quasiAffine_proper` : `s : F ⟶ Spec K` proper with `F` quasi-affine implies `Finite F`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Ji.GFD

/-- A quasi-affine scheme proper over a field has finitely many points. -/
theorem finite_of_quasiAffine_proper {F : Scheme.{u}} {K : Type u} [Field K]
    (s : F ⟶ Spec (.of K)) [IsProper s] [F.IsQuasiAffine] : Finite F := by
  have hnat : F.toSpecΓ ≫ Spec.map s.appTop = s ≫ (Spec (.of K)).toSpecΓ :=
    (Scheme.toSpecΓ_naturality s).symm
  haveI : IsProper (F.toSpecΓ ≫ Spec.map s.appTop) := by
    rw [hnat]; infer_instance
  haveI hsep : IsSeparated (Spec.map s.appTop) := inferInstance
  haveI : IsProper F.toSpecΓ :=
    MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) F.toSpecΓ
      (Spec.map s.appTop) hsep this
  haveI : IsFinite F.toSpecΓ := (IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr ⟨inferInstance, inferInstance⟩
  haveI : IsAffine F := isAffine_of_isAffineHom F.toSpecΓ
  haveI : IsFinite s := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  haveI : Subsingleton (Spec (.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have h1 := s.finite_preimage_singleton (Classical.arbitrary (Spec (.of K)))
  have h2 : (Set.univ : Set F) = s ⁻¹' {Classical.arbitrary (Spec (.of K))} := by
    ext x
    simp only [Set.mem_univ, Set.mem_preimage, Set.mem_singleton_iff, true_iff]
    exact Subsingleton.elim _ _
  rw [← h2] at h1
  exact Set.finite_univ_iff.mp h1

end KLOS.Ji.GFD

end
