module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CenteredExponentialMoments
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace DirichletWeylBound.ShortCenteredMoments
open CenteredExponentialMoments

/-- Centered moments preserve the short-window scale rather than the spectral center. -/
def moment (b Δ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  |t-b|^j * Real.exp (-|(t-b)/Δ|) * (1+|t|)

lemma moment_nonneg (b Δ : ℝ) (j : ℕ) (t : ℝ) : 0 ≤ moment b Δ j t := by
  unfold moment
  positivity

lemma moment_le_rescaled {T Δ b : ℝ} (hT : 1 ≤ T) (hΔ : 0 < Δ) (hΔT : Δ ≤ T)
    (hb : |b| ≤ T) (j : ℕ) (t : ℝ) :
    moment b Δ j t ≤ 2*T*Δ^j*base (j+1) ((t-b)/Δ) := by
  have hcenter : |t-b| = Δ*|(t-b)/Δ| := by
    rw [abs_div,abs_of_pos hΔ,mul_div_cancel₀ _ hΔ.ne']
  have hc : |t-b|^j ≤ Δ^j*(1+|(t-b)/Δ|)^j := by
    rw [hcenter,mul_pow]
    gcongr
    linarith [abs_nonneg ((t-b)/Δ)]
  have hp := packet_le_rescaled hT hΔ hΔT hb 1 t
  calc
    moment b Δ j t = |t-b|^j*packet b Δ 1 t := by simp only [moment,packet,pow_one,mul_assoc]
    _ ≤ (Δ^j*(1+|(t-b)/Δ|)^j)*((2*T)^1*base 1 ((t-b)/Δ)) :=
      mul_le_mul hc hp (packet_nonneg _ _ _ _) (by positivity)
    _ = _ := by unfold base; rw [pow_succ]; ring

lemma integrable_moment {T Δ b : ℝ} (hT : 1 ≤ T) (hΔ : 0 < Δ) (hΔT : Δ ≤ T)
    (hb : |b| ≤ T) (j : ℕ) : Integrable (moment b Δ j) := by
  have hi := ((integrable_base (j+1)).comp_div hΔ.ne').comp_sub_right b
  apply (hi.const_mul (2*T*Δ^j)).mono' (by unfold moment; fun_prop)
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_of_nonneg (moment_nonneg b Δ j t)]
  exact moment_le_rescaled hT hΔ hΔT hb j t

lemma exists_centered_moment (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ T Δ b : ℝ,
    1 ≤ T → 0 < Δ → Δ ≤ T → |b| ≤ T →
    Integrable (moment b Δ j) ∧ (∫ t : ℝ, moment b Δ j t) ≤ C*Δ^(j+1)*T := by
  let M : ℝ := ∫ u : ℝ, base (j+1) u
  have hM : 0 ≤ M := integral_nonneg (base_nonneg _)
  refine ⟨2*(M+1),by positivity,?_⟩
  intro T Δ b hT hΔ hΔT hb
  refine ⟨integrable_moment hT hΔ hΔT hb j,?_⟩
  calc
    _ ≤ ∫ t : ℝ, (2*T*Δ^j)*base (j+1) ((t-b)/Δ) :=
      integral_mono (integrable_moment hT hΔ hΔT hb j)
        ((((integrable_base (j+1)).comp_div hΔ.ne').comp_sub_right b).const_mul _)
        (moment_le_rescaled hT hΔ hΔT hb j)
    _ = 2*T*Δ^j*(Δ*M) := by rw [integral_const_mul,integral_rescaled_base hΔ]
    _ ≤ _ := by rw [pow_succ];nlinarith [show 0 ≤ T*Δ^j*Δ by positivity]

end DirichletWeylBound.ShortCenteredMoments
