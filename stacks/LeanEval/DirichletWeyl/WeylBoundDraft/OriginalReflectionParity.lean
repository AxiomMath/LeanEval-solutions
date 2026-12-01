module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionFourierModes
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalInfinityZeroMode

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalReflectionParity
open UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode ReflectionDomainMass
open HyperbolicQuotient CuspNebentypus
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- The actual even projection of an original quotient vector. -/
def evenPart (F : DomainL2 q) : DomainL2 q := (1/2:ℂ) • (F+OriginalReflection.operator χ F)

/-- The actual odd projection of an original quotient vector. -/
def oddPart (F : DomainL2 q) : DomainL2 q := (1/2:ℂ) • (F-OriginalReflection.operator χ F)

lemma add_parts (F : DomainL2 q) : evenPart χ F+oddPart χ F=F := by
  unfold evenPart oddPart
  module

lemma even_reflection (F : DomainL2 q) :
    OriginalReflection.operator χ (evenPart χ F)=evenPart χ F := by
  simp only [evenPart,map_smul,map_add,OriginalReflection.operator_involutive]
  rw [add_comm]

lemma odd_reflection (F : DomainL2 q) :
    OriginalReflection.operator χ (oddPart χ F)=-(oddPart χ F) := by
  simp only [oddPart,map_smul,map_sub,OriginalReflection.operator_involutive]
  module

variable [NeZero q]

lemma even_cuspidal (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    evenPart χ F ∈ CuspidalZeroModeClosed.closedSubmodule χ :=
  (CuspidalZeroModeClosed.closedSubmodule χ).smul_mem _
    ((CuspidalZeroModeClosed.closedSubmodule χ).add_mem hF (ReflectionCuspidal.preserves χ F hF))

lemma odd_cuspidal (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    oddPart χ F ∈ CuspidalZeroModeClosed.closedSubmodule χ :=
  (CuspidalZeroModeClosed.closedSubmodule χ).smul_mem _
    ((CuspidalZeroModeClosed.closedSubmodule χ).sub_mem hF (ReflectionCuspidal.preserves χ F hF))

/-- Genuine original mode linearity for scalar multiplication, with all AE transports explicit. -/
lemma mode_smul (c : ℂ) (F : DomainL2 q) (σ : KloostermanCosets.SL2) (n : ℤ) :
    CuspFourierMode.mode χ (c • F) σ n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => c*CuspFourierMode.mode χ F σ n y) := by
  have hh := CuspSliceAE.slice_ae (q := q) (measurable_representative χ _)
    (measurable_const.mul (measurable_representative χ F)) (representative_smul χ c F) σ
  filter_upwards [hh] with y hy
  simp only [ReflectionFourierModes.mode_coeff,UnitIntervalFourier.coeff]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  change CuspTailEnergy.slice (q := q) (representative χ (c • F)) σ y x=
    c*CuspTailEnergy.slice (q := q) (representative χ F) σ y x at hx
  rw [hx]
  ring

/-- Literal infinity modes of a reflection eigenvector have the corresponding frequency parity. -/
lemma mode_parity (c : ℂ) (F : DomainL2 q) (hF : OriginalReflection.operator χ F=c • F)
    (n : ℤ) :
    CuspFourierMode.mode χ F 1 (-n) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => c*CuspFourierMode.mode χ F 1 n y) := by
  have hh := ReflectionFourierModes.mode_infinity χ F (OriginalInfinityZeroMode.singular_one χ) n
  rw [hF] at hh
  exact hh.symm.trans (mode_smul χ c F 1 n)

lemma even_modes (F : DomainL2 q) (n : ℤ) :
    CuspFourierMode.mode χ (evenPart χ F) 1 (-n) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      CuspFourierMode.mode χ (evenPart χ F) 1 n := by
  simpa only [one_mul] using mode_parity χ 1 (evenPart χ F)
    (by simpa only [one_smul] using even_reflection χ F) n

lemma odd_modes (F : DomainL2 q) (n : ℤ) :
    CuspFourierMode.mode χ (oddPart χ F) 1 (-n) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => -CuspFourierMode.mode χ (oddPart χ F) 1 n y) := by
  simpa only [neg_one_mul] using mode_parity χ (-1) (oddPart χ F)
    (by simpa only [neg_one_smul] using odd_reflection χ F) n

end DirichletWeylBound.OriginalReflectionParity
