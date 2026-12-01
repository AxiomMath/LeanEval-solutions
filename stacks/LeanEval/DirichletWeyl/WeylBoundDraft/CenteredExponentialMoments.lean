module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace DirichletWeylBound.CenteredExponentialMoments

@[expose]
def base (n : ℕ) (u : ℝ) : ℝ := Real.exp (-|u|)*(1+|u|)^n

@[expose]
def packet (b Δ : ℝ) (n : ℕ) (t : ℝ) : ℝ := Real.exp (-|(t-b)/Δ|)*(1+|t|)^n

@[expose]
def paired (T Δ : ℝ) (n : ℕ) (t : ℝ) : ℝ := packet T Δ n t+packet (-T) Δ n t

lemma base_nonneg (n : ℕ) (u : ℝ) : 0 ≤ base n u := by unfold base; positivity
lemma packet_nonneg (b Δ : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ packet b Δ n t := by unfold packet; positivity
lemma paired_nonneg (T Δ : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ paired T Δ n t :=
  add_nonneg (packet_nonneg T Δ n t) (packet_nonneg (-T) Δ n t)

lemma one_add_pow_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1+u)^n ≤ 2^n*(1+u^n) := by
  by_cases h : u ≤ 1
  · calc
      (1+u)^n ≤ (2:ℝ)^n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by have := pow_nonneg hu n; linarith)
  · calc
      _ ≤ (2*u)^n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2^n*u^n := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith

lemma integrable_abs_pow_exp (n : ℕ) : Integrable (fun u : ℝ => |u|^n*Real.exp (-|u|)) := by
  have hi : IntegrableOn (fun u : ℝ => u^n*Real.exp (-u)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, one_mul, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have hp : IntegrableOn (fun u : ℝ => |u|^n*Real.exp (-|u|)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hi.congr_fun (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
  have hn : IntegrableOn (fun u : ℝ => |u|^n*Real.exp (-|u|)) (Iic 0) := by
    simpa only [neg_zero,abs_neg] using IntegrableOn.comp_neg_Iic (μ := volume) (c := (0 : ℝ))
      (f := fun u : ℝ => |u|^n*Real.exp (-|u|)) (by simpa only [neg_zero] using hp)
  simpa only [Iic_union_Ici, integrableOn_univ] using hn.union hp

lemma base_le (n : ℕ) (u : ℝ) :
    base n u ≤ 2^n*(Real.exp (-|u|)+|u|^n*Real.exp (-|u|)) := by
  apply (mul_le_mul_of_nonneg_left (one_add_pow_le n (abs_nonneg u)) (Real.exp_pos _).le).trans_eq
  ring

lemma integrable_base (n : ℕ) : Integrable (base n) := by
  have hi0 : Integrable (fun u : ℝ => Real.exp (-|u|)) := by
    simpa only [pow_zero,one_mul] using integrable_abs_pow_exp 0
  apply ((hi0.add (integrable_abs_pow_exp n)).const_mul (2^n)).mono' (by unfold base; fun_prop)
  filter_upwards [] with u
  rw [Real.norm_eq_abs,abs_of_nonneg (base_nonneg n u)]
  exact base_le n u

lemma packet_le_rescaled {T Δ b : ℝ} (hT : 1 ≤ T) (hΔ : 0 < Δ) (hΔT : Δ ≤ T)
    (hb : |b| ≤ T) (n : ℕ) (t : ℝ) :
    packet b Δ n t ≤ (2*T)^n*base n ((t-b)/Δ) := by
  have hu : |t| ≤ Δ*|(t-b)/Δ|+|b| := by
    rw [abs_div,abs_of_pos hΔ,mul_div_cancel₀ _ hΔ.ne']
    simpa only [sub_add_cancel] using abs_add_le (t-b) b
  have hh : 1+|t| ≤ (2*T)*(1+|(t-b)/Δ|) := by
    nlinarith [abs_nonneg ((t-b)/Δ),mul_le_mul_of_nonneg_right hΔT (abs_nonneg ((t-b)/Δ))]
  unfold packet base
  calc
    _ ≤ Real.exp (-|(t-b)/Δ|)*((2*T)*(1+|(t-b)/Δ|))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh n) (Real.exp_pos _).le
    _ = _ := by rw [mul_pow]; ring

lemma integral_rescaled_base {Δ : ℝ} (hΔ : 0 < Δ) (b : ℝ) (n : ℕ) :
    ∫ t : ℝ, base n ((t-b)/Δ) = Δ*∫ u : ℝ, base n u := by
  rw [integral_sub_right_eq_self (fun t : ℝ => base n (t/Δ)) b,Measure.integral_comp_div]
  simp only [abs_of_pos hΔ,smul_eq_mul]

lemma integrable_packet {T Δ b : ℝ} (hT : 1 ≤ T) (hΔ : 0 < Δ) (hΔT : Δ ≤ T)
    (hb : |b| ≤ T) (n : ℕ) : Integrable (packet b Δ n) := by
  have hi := ((integrable_base n).comp_div hΔ.ne').comp_sub_right b
  apply (hi.const_mul ((2*T)^n)).mono' (by unfold packet; fun_prop)
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_of_nonneg (packet_nonneg b Δ n t)]
  exact packet_le_rescaled hT hΔ hΔT hb n t

lemma exists_paired_moment (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ T Δ : ℝ,
    1 ≤ T → 0 < Δ → Δ ≤ T → Integrable (paired T Δ n) ∧
      (∫ t : ℝ, paired T Δ n t) ≤ C*Δ*T^n := by
  let M : ℝ := ∫ u : ℝ, base n u
  have hM : 0 ≤ M := integral_nonneg (base_nonneg n)
  refine ⟨2^(n+1)*(M+1),by positivity,fun T Δ hT hΔ hΔT => ?_⟩
  have hp := integrable_packet hT hΔ hΔT (show |T| ≤ T by rw [abs_of_pos (by linarith : 0 < T)]) n
  have hm := integrable_packet hT hΔ hΔT (show |-T| ≤ T by rw [abs_neg,abs_of_pos (by linarith : 0 < T)]) n
  refine ⟨hp.add hm,?_⟩
  have hb (b : ℝ) (hb : |b| ≤ T) : ∫ t : ℝ, packet b Δ n t ≤ (2*T)^n*(Δ*M) := by
    calc
      _ ≤ ∫ t : ℝ, (2*T)^n*base n ((t-b)/Δ) :=
        integral_mono (integrable_packet hT hΔ hΔT hb n)
          ((((integrable_base n).comp_div hΔ.ne').comp_sub_right b).const_mul _) (packet_le_rescaled hT hΔ hΔT hb n)
      _ = _ := by rw [integral_const_mul,integral_rescaled_base hΔ b n]
  change (∫ t : ℝ, packet T Δ n t+packet (-T) Δ n t) ≤ _
  rw [integral_add hp hm]
  calc
    _ ≤ (2*T)^n*(Δ*M)+(2*T)^n*(Δ*M) := add_le_add
      (hb T (by rw [abs_of_pos (by linarith : 0 < T)]))
      (hb (-T) (by rw [abs_neg,abs_of_pos (by linarith : 0 < T)]))
    _ ≤ _ := by rw [mul_pow,pow_succ]; nlinarith [show 0 ≤ 2^n*Δ*T^n by positivity]

lemma tendsto_base (n : ℕ) : Tendsto (base n) (cocompact ℝ) (𝓝 0) := by
  have habs : Tendsto (abs : ℝ → ℝ) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_abs_atBot_atTop.sup tendsto_abs_atTop_atTop
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp habs
  have hn := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) 1 (by norm_num)).comp habs
  simp only [Real.rpow_natCast,Function.comp_def,neg_mul,one_mul] at h0 hn
  apply squeeze_zero' (Eventually.of_forall (base_nonneg n)) (Eventually.of_forall (base_le n))
  simpa only [zero_add,mul_zero] using (h0.add hn).const_mul (2^n)

lemma tendsto_packet_atTop {T Δ b : ℝ} (hT : 1 ≤ T) (hΔ : 0 < Δ) (hΔT : Δ ≤ T)
    (hb : |b| ≤ T) (n : ℕ) : Tendsto (packet b Δ n) atTop (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ => t-b) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-b) tendsto_id
  have ha : Tendsto (fun t : ℝ => (t-b)/Δ) atTop (cocompact ℝ) :=
    (hsub.atTop_div_const hΔ).mono_right atTop_le_cocompact
  apply squeeze_zero' (Eventually.of_forall (packet_nonneg b Δ n))
    (Eventually.of_forall (packet_le_rescaled hT hΔ hΔT hb n))
  simpa only [Function.comp_def,mul_zero] using ((tendsto_base n).comp ha).const_mul ((2*T)^n)

lemma tendsto_packet_atBot {T Δ b : ℝ} (hT : 1 ≤ T) (hΔ : 0 < Δ) (hΔT : Δ ≤ T)
    (hb : |b| ≤ T) (n : ℕ) : Tendsto (packet b Δ n) atBot (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ => t-b) atBot atBot := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atBot_add_const_right atBot (-b) tendsto_id
  have ha : Tendsto (fun t : ℝ => (t-b)/Δ) atBot (cocompact ℝ) :=
    (hsub.atBot_div_const hΔ).mono_right atBot_le_cocompact
  apply squeeze_zero' (Eventually.of_forall (packet_nonneg b Δ n))
    (Eventually.of_forall (packet_le_rescaled hT hΔ hΔT hb n))
  simpa only [Function.comp_def,mul_zero] using ((tendsto_base n).comp ha).const_mul ((2*T)^n)

lemma tendsto_paired {T Δ : ℝ} (hT : 1 ≤ T) (hΔ : 0 < Δ) (hΔT : Δ ≤ T) (n : ℕ) :
    Tendsto (paired T Δ n) atTop (𝓝 0) ∧ Tendsto (paired T Δ n) atBot (𝓝 0) := by
  have hp : |T| ≤ T := by rw [abs_of_pos (by linarith : 0 < T)]
  have hm : |-T| ≤ T := by rw [abs_neg]; exact hp
  constructor
  · change Tendsto (fun t => packet T Δ n t+packet (-T) Δ n t) atTop (𝓝 0)
    simpa only [zero_add] using (tendsto_packet_atTop hT hΔ hΔT hp n).add (tendsto_packet_atTop hT hΔ hΔT hm n)
  · change Tendsto (fun t => packet T Δ n t+packet (-T) Δ n t) atBot (𝓝 0)
    simpa only [zero_add] using (tendsto_packet_atBot hT hΔ hΔT hp n).add (tendsto_packet_atBot hT hΔ hΔT hm n)

end DirichletWeylBound.CenteredExponentialMoments
