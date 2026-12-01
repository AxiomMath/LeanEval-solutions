module
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.SinhCompactification

/-- Entire completion of sinh(z)/z, with its genuine value 1 at the origin. -/
def quotient : ℝ→ℝ := dslope Real.sinh 0

lemma quotient_zero : quotient 0=1 := by simp [quotient,Real.deriv_sinh]

lemma quotient_eq {z : ℝ}(hz : z≠0) : quotient z=Real.sinh z/z := by
  simp [quotient,dslope_of_ne _ hz,slope,div_eq_mul_inv,mul_comm]

lemma mul_quotient (z : ℝ) : z*quotient z=Real.sinh z := by
  simpa only [quotient,sub_zero,Real.sinh_zero,smul_eq_mul] using sub_smul_dslope Real.sinh 0 z

lemma contDiff_quotient : ContDiff ℝ ∞ quotient := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z=0
  · subst z
    obtain ⟨p,hp⟩ := (Real.analyticAt_sinh (x:=0))
    exact (show AnalyticAt ℝ quotient 0 from ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩).contDiffAt
  · have he : quotient=ᶠ[𝓝 z] fun x=>Real.sinh x/x := by
      filter_upwards [eventually_ne_nhds hz] with x hx
      exact quotient_eq hx
    exact (Real.contDiff_sinh.contDiffAt.div contDiffAt_id hz).congr_of_eventuallyEq he

lemma quotient_even (z : ℝ) : quotient (-z)=quotient z := by
  by_cases hz : z=0
  · subst z;simp
  · simp [quotient_eq (neg_ne_zero.mpr hz),quotient_eq hz,Real.sinh_neg]

lemma quotient_one_le (z : ℝ) : 1≤quotient z := by
  rcases lt_trichotomy z 0 with hz|hz|hz
  · rw [←quotient_even z,quotient_eq (neg_pos.mpr hz).ne']
    exact (le_div_iff₀ (neg_pos.mpr hz)).mpr (by simpa only [one_mul] using (Real.self_le_sinh_iff.mpr (neg_pos.mpr hz).le))
  · subst z;rw [quotient_zero]
  · rw [quotient_eq hz.ne']
    exact (le_div_iff₀ hz).mpr (by simpa only [one_mul] using (Real.self_le_sinh_iff.mpr hz.le))

/-- Nonsingular exact replacement for sinh(r*w)/r at r=0. -/
def scaled (p : ℝ×ℝ) : ℝ := p.2*quotient (p.1*p.2)

lemma contDiff_scaled : ContDiff ℝ ∞ scaled :=
  contDiff_snd.mul (contDiff_quotient.comp (contDiff_fst.mul contDiff_snd))

lemma scaled_zero (w : ℝ) : scaled (0,w)=w := by simp [scaled,quotient_zero]

lemma scaled_eq {r : ℝ}(hr : r≠0)(w : ℝ) : scaled (r,w)=Real.sinh (r*w)/r := by
  apply (eq_div_iff hr).mpr
  calc
    scaled (r,w)*r=(r*w)*quotient (r*w) := by unfold scaled;ring
    _ = _ := mul_quotient _

lemma rescale {X : ℝ}(hX : X≠0)(w : ℝ) : X*Real.sinh (w/X)=scaled (X⁻¹,w) := by
  rw [scaled_eq (inv_ne_zero hX),div_inv_eq_mul,show w/X=X⁻¹*w by ring]
  ring

/-- Every fixed compact chart has uniformly bounded true jets through any chosen order,
including the limiting face r=0. -/
lemma exists_scaled_jets {K : Set (ℝ×ℝ)}(hK : IsCompact K)(N : ℕ) :
    ∃C : ℝ,1≤C ∧ ∀j≤N,∀p∈K,‖iteratedFDeriv ℝ j scaled p‖≤C :=
  CompactJetBounds.exists_jet_bound contDiff_scaled hK N

end DirichletWeylBound.SinhCompactification
