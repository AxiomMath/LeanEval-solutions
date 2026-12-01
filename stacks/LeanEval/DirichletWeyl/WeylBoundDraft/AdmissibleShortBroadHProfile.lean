module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadFourCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortBroadHProfile
open ProductMellin HOctantPoisson

/-- Literal original H profile with a specified real coordinate cutoff. -/
def withCutoff {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (v : DyadicTailSummation.Index)
    (e : Signs) (ψ : Space 4 → ℝ) (x : Space 4) : ℂ :=
  AdmissibleShortHFullFamily.coefficient q v*
    AdmissibleShortHProfile.weight χ b T Δ ((v.1+1:ℕ):ℝ) v.2 e ψ x

def broad {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) : Space 4 → ℂ :=
  withCutoff χ b T Δ v e (BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M))

def boundary {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) : Space 4 → ℂ :=
  withCutoff χ b T Δ v e (BroadFourCutoff.error (AdmissibleShortHFullFamily.cutoffs q T M))

/-- Exact original-profile replacement for both original kernel Booleans, before projection. -/
theorem original_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) :
    AdmissibleShortHFullFamily.profile χ b T Δ M v e=broad χ b T Δ M v e-boundary χ b T Δ M v e := by
  funext x
  simp only [Pi.sub_apply]
  unfold AdmissibleShortHFullFamily.profile AdmissibleShortHFinite.profile broad boundary withCutoff
    AdmissibleShortHProfile.weight
  rw [BroadFourCutoff.split]
  push_cast
  ring

lemma smooth_broad {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) :
    ContDiff ℝ ∞ (broad χ b T Δ M v e) :=
  contDiff_const.mul (AdmissibleShortHProfile.smooth χ b T hΔ (by positivity) v.2 e
    (BroadFourCutoff.smooth _) (fun _=>by norm_num) (BroadFourCutoff.support _))

lemma smooth_boundary {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) :
    ContDiff ℝ ∞ (boundary χ b T Δ M v e) :=
  contDiff_const.mul (AdmissibleShortHProfile.smooth χ b T hΔ (by positivity) v.2 e
    (BroadFourCutoff.smooth_error _) (fun _=>by norm_num) ((BroadFourCutoff.support_error _).trans (BroadFourCutoff.support _)))

lemma sampled_withCutoff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T Δ : ℝ) (v : DyadicTailSummation.Index) (e : Signs) (ψ : Space 4 → ℝ)
    (z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (withCutoff χ b T Δ v e ψ) z=
      AdmissibleShortHFullFamily.coefficient q v*(ψ (HSeriesMellin.point z):ℂ)*
        AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
          (octant e (HActualMellin.frequency z)) := by
  have h := AdmissibleShortHProfile.sampled_eq χ hχ b T Δ ((v.1+1:ℕ):ℝ) v.2 e ψ z
  have hh := congrArg (fun x : ℂ=>AdmissibleShortHFullFamily.coefficient q v*x) h.symm
  simpa only [HSeriesMellin.weightedTerm,withCutoff,AdmissibleShortHProfile.sampled,
    AdmissibleShortDyadicPoisson.positiveTerm,mul_assoc,mul_left_comm] using hh

/-- The boundary term is a bounded mask of the genuine original positive Poisson term. -/
lemma norm_boundary_sample_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T Δ : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (z : GlobalHSeries.Index) :
    ‖HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (boundary χ b T Δ M v e) z‖≤
      ‖AdmissibleShortHFullFamily.coefficient q v‖*
        ‖AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
          (octant e (HActualMellin.frequency z))‖ := by
  rw [boundary,sampled_withCutoff χ hχ,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (BroadFourCutoff.error_nonneg _ _)]
  have h := BroadFourCutoff.error_le_one (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z)
  calc
    _ ≤ ‖AdmissibleShortHFullFamily.coefficient q v‖*1*
      ‖AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
        (octant e (HActualMellin.frequency z))‖ := by gcongr
    _ = _ := by ring

/-- Its actual support lies outside at least one original cutoff coordinate. -/
lemma boundary_sample_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool)
    (T Δ : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (z : GlobalHSeries.Index)
    (hz : ∀i,HSeriesMellin.point z i≤AdmissibleShortHFullFamily.cutoffs q T M i) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (boundary χ b T Δ M v e) z=0 := by
  simp [HSeriesMellin.weightedTerm,boundary,withCutoff,AdmissibleShortHProfile.weight,
    BroadFourCutoff.error_zero hz]

end DirichletWeylBound.AdmissibleShortBroadHProfile
