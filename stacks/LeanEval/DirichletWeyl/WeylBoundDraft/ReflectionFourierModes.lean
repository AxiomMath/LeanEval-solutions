module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionCuspidal
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierMode

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionFourierModes
open UpperHalfPlane HyperbolicQuotient EffectiveNebentypus ReflectionMatrix ReflectionCuspCoordinates
open MeasureTheory CompactQuotientL2 CuspidalZeroMode ReflectionDomainMass CuspNebentypus
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma mode_coeff (F : DomainL2 q) (σ : KloostermanCosets.SL2) (n : ℤ) (y : ℝ) :
    CuspFourierMode.mode χ F σ n y=UnitIntervalFourier.coeff
      (CuspTailEnergy.slice (q := q) (representative χ F) σ y) n := rfl

/-- Actual original AE Fourier action at every integral singular cusp: reflection reverses frequency. -/
lemma mode_reflection (F : DomainL2 q) (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ) :
    CuspFourierMode.mode χ (OriginalReflection.operator χ F) σ n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      CuspFourierMode.mode χ F (sl σ) (-n) := by
  have hh := CuspSliceAE.slice_ae (q := q) (measurable_representative χ _) (measurable_transformed χ F)
    (OriginalReflection.operator_representative χ F) σ
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioi] with y hy hyp
  have hp := OriginalAllCuspZeroMode.slice_periodic χ (F := representative χ F) (fun g z => by
    rw [← gamma0Projection_smul,representative_automorphic,character_projection])
    (sl σ) (singular_sl χ σ hs) hyp
  rw [mode_coeff,mode_coeff]
  calc
    _ = UnitIntervalFourier.coeff (CuspTailEnergy.slice (q := q) (transformed χ F) σ y) n := by
      apply integral_congr_ae
      filter_upwards [hy] with x hx
      exact congrArg (CuspFourierPhase.phase (-n) x * ·) hx
    _ = UnitIntervalFourier.coeff (CuspTailEnergy.slice (q := q) (representative χ F) (sl σ) y) (-n) := by
      rw [show CuspTailEnergy.slice (q := q) (transformed χ F) σ y =
        (fun x => CuspTailEnergy.slice (q := q) (representative χ F) (sl σ) y (-x)) from
          funext (slice (representative χ F) σ hyp)]
      exact PeriodicReflection.coeff hp n

/-- At the literal infinity matrix the actual coefficient simply changes n to -n. -/
lemma mode_infinity (F : DomainL2 q) (hs : Singular χ 1) (n : ℤ) :
    CuspFourierMode.mode χ (OriginalReflection.operator χ F) 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      CuspFourierMode.mode χ F 1 (-n) := by
  have he : sl (1 : KloostermanCosets.SL2)=1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl]
  simpa only [he] using mode_reflection χ F 1 hs n

end DirichletWeylBound.ReflectionFourierModes
