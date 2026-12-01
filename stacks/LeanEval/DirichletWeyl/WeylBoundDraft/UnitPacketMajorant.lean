module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CenteredExponentialMoments
import Mathlib.MeasureTheory.Group.Integral

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.UnitPacketMajorant
open Real MeasureTheory Set Filter CenteredExponentialMoments
open scoped Topology

lemma integrable_centered (n : ℕ) (b : ℝ) : Integrable (fun t : ℝ => base n (t-b)) :=
  (integrable_base n).comp_sub_right b

lemma integral_centered (n : ℕ) (b : ℝ) :
    (∫ t : ℝ, base n (t-b)) = ∫ t : ℝ, base n t := integral_sub_right_eq_self _ b

lemma tendsto_centered (n : ℕ) (b : ℝ) :
    Tendsto (fun t : ℝ => base n (t-b)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => base n (t-b)) atBot (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t-b) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-b) tendsto_id
  have hb : Tendsto (fun t : ℝ => t-b) atBot atBot := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atBot_add_const_right atBot (-b) tendsto_id
  exact ⟨(tendsto_base n).comp (ht.mono_right atTop_le_cocompact),
    (tendsto_base n).comp (hb.mono_right atBot_le_cocompact)⟩

lemma center_height {T b : ℝ} (hT : 1≤T) (hb : |b|≤T) (t : ℝ) :
    1+|t| ≤ 2*T*(1+|t-b|) := by
  have ht : |t|≤|t-b|+|b| := by simpa using abs_add_le (t-b) b
  nlinarith [abs_nonneg (t-b),mul_nonneg (sub_nonneg.mpr hT) (abs_nonneg (t-b))]

lemma exists_exp_power (A : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ v : ℝ,
    Real.exp (-|v|/2) ≤ C*(1+|v|)^(-(A:ℝ)) := by
  refine ⟨2^A*(A.factorial:ℝ)*Real.exp 1,by positivity,?_⟩
  intro v
  have hf : 0<(A.factorial:ℝ) := by positivity
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (1+|v|/2) (by positivity) A)
  have hb : (1+|v|)^A*Real.exp (-|v|/2) ≤ 2^A*(A.factorial:ℝ)*Real.exp 1 := by
    calc
      _ ≤ (2*(1+|v|/2))^A*Real.exp (-|v|/2) := by gcongr;linarith [abs_nonneg v]
      _ = 2^A*((1+|v|/2)^A*Real.exp (-|v|/2)) := by rw [mul_pow];ring
      _ ≤ 2^A*((Real.exp (1+|v|/2)*(A.factorial:ℝ))*Real.exp (-|v|/2)) := by gcongr
      _ = _ := by
        have he : Real.exp (1+|v|/2)*Real.exp (-|v|/2)=Real.exp 1 := by rw [← Real.exp_add];congr 1;ring
        calc
          _ = 2^A*(A.factorial:ℝ)*(Real.exp (1+|v|/2)*Real.exp (-|v|/2)) := by ring
          _ = _ := by rw [he]
  rw [Real.rpow_neg (by positivity : 0≤1+|v|),Real.rpow_natCast,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0<(1+|v|)^A)).mpr
  simpa only [mul_comm] using hb

end DirichletWeylBound.UnitPacketMajorant
