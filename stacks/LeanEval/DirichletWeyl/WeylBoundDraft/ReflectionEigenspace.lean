module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflectionParity
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspidalEigenspace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionEigenspace
open CompactQuotientL2 OriginalCuspidalEigenspace
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual reflected vector in the original closed cuspidal space. -/
def restricted : CuspidalZeroModeClosed.closedSubmodule χ →L[ℂ]
    CuspidalZeroModeClosed.closedSubmodule χ :=
  (OriginalReflection.operator χ).restrict (fun F hF => ReflectionCuspidal.preserves χ F hF)

lemma restricted_value (F : CuspidalZeroModeClosed.closedSubmodule χ) :
    (restricted χ F).val=OriginalReflection.operator χ F.val := rfl

lemma restricted_involutive (F : CuspidalZeroModeClosed.closedSubmodule χ) :
    restricted χ (restricted χ F)=F := Subtype.ext (OriginalReflection.operator_involutive χ F.val)

lemma restricted_symmetric : (restricted χ).toLinearMap.IsSymmetric := by
  intro F G
  exact OriginalReflection.symmetric χ F.val G.val

lemma restricted_commute : (resolvent χ).comp (restricted χ) =
    (restricted χ).comp (resolvent χ) := by
  apply ContinuousLinearMap.ext
  intro F
  apply Subtype.ext
  exact (ReflectionLaplacian.baseResolvent_commute χ F.val).symm

lemma preserves (lam : ℝ) (F : CuspidalZeroModeClosed.closedSubmodule χ)
    (hF : F ∈ space χ lam) : restricted χ F ∈ space χ lam :=
  map_mem_of_commute χ lam (restricted χ) (restricted_commute χ) F hF

/-- Reflection on the exact original Laplacian spectral subspace. -/
def spaceMap (lam : ℝ) : space χ lam →ₗ[ℂ] space χ lam where
  toFun F := ⟨restricted χ F.val,preserves χ lam F.val F.property⟩
  map_add' F G := Subtype.ext (map_add (restricted χ) F.val G.val)
  map_smul' c F := Subtype.ext (map_smul (restricted χ) c F.val)

lemma spaceMap_involutive (lam : ℝ) (F : space χ lam) :
    spaceMap χ lam (spaceMap χ lam F)=F := Subtype.ext (restricted_involutive χ F.val)

/-- Genuine even and odd vectors remain inside the SAME original spectral subspace. -/
def even (lam : ℝ) (F : space χ lam) : space χ lam := (1/2:ℂ) • (F+spaceMap χ lam F)
def odd (lam : ℝ) (F : space χ lam) : space χ lam := (1/2:ℂ) • (F-spaceMap χ lam F)

lemma add_parts (lam : ℝ) (F : space χ lam) : even χ lam F+odd χ lam F=F := by
  apply Subtype.ext
  apply Subtype.ext
  exact OriginalReflectionParity.add_parts χ F.val.val

lemma even_value (lam : ℝ) (F : space χ lam) :
    (even χ lam F).val.val=OriginalReflectionParity.evenPart χ F.val.val := rfl

lemma odd_value (lam : ℝ) (F : space χ lam) :
    (odd χ lam F).val.val=OriginalReflectionParity.oddPart χ F.val.val := rfl

lemma even_reflection (lam : ℝ) (F : space χ lam) :
    spaceMap χ lam (even χ lam F)=even χ lam F := by
  apply Subtype.ext
  apply Subtype.ext
  exact OriginalReflectionParity.even_reflection χ F.val.val

lemma odd_reflection (lam : ℝ) (F : space χ lam) :
    spaceMap χ lam (odd χ lam F)=-(odd χ lam F) := by
  apply Subtype.ext
  apply Subtype.ext
  exact OriginalReflectionParity.odd_reflection χ F.val.val

lemma even_modes (lam : ℝ) (F : space χ lam) (n : ℤ) :
    CuspFourierMode.mode χ (even χ lam F).val.val 1 (-n) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))]
      CuspFourierMode.mode χ (even χ lam F).val.val 1 n :=
  OriginalReflectionParity.even_modes χ F.val.val n

lemma odd_modes (lam : ℝ) (F : space χ lam) (n : ℤ) :
    CuspFourierMode.mode χ (odd χ lam F).val.val 1 (-n) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => -CuspFourierMode.mode χ (odd χ lam F).val.val 1 n y) :=
  OriginalReflectionParity.odd_modes χ F.val.val n

end DirichletWeylBound.ReflectionEigenspace
