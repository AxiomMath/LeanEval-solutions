module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSinhNear
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.ShortSinhOscillatory
open ShortSinhReciprocal ShortSmallCutoff

def osc (x b v : ℝ) : ℂ := Complex.exp (I*((x*Real.sinh v+2*b*v : ℝ) : ℂ))
lemma norm_osc (x b v : ℝ) : ‖osc x b v‖=1 := Complex.norm_exp_I_mul_ofReal _
lemma continuous_osc (x b : ℝ) : Continuous (osc x b) := by unfold osc; fun_prop

lemma normalized_osc (x b : ℝ) {H : ℝ} (hH : H≠0) (v : ℝ) :
    osc x b v=CompactPartialIBP.osc H (phase (x/H) (2*b/H)) v := by
  unfold osc CompactPartialIBP.osc phase
  congr 1
  have he : x*Real.sinh v+2*b*v=H*((x/H)*Real.sinh v+(2*b/H)*v) := by
    field_simp
  rw [he,Complex.ofReal_mul]
  ring

lemma integral_split {a : ℝ → ℂ} (ha : Continuous a) (hia : Integrable a) (x b R : ℝ) :
    (∫ v : ℝ, a v*osc x b v)=
      (∫ v : ℝ, cutoff (v/R)*a v*osc x b v)+
      (∫ v : ℝ, (1-cutoff (v/R))*a v*osc x b v) := by
  have hi (c : ℝ → ℂ) (hc : Continuous c) (hb : ∀ v, ‖c v‖≤1) :
      Integrable (fun v => c v*a v*osc x b v) := by
    apply hia.norm.mono' ((hc.mul ha).mul (continuous_osc x b)).aestronglyMeasurable
    exact Eventually.of_forall (fun v => by
      change ‖c v*a v*osc x b v‖≤‖a v‖
      rw [norm_mul,norm_mul,norm_osc,mul_one]
      exact (mul_le_mul_of_nonneg_right (hb v) (norm_nonneg _)).trans_eq (one_mul _))
  have hc : Continuous (fun v => cutoff (v/R)) := smooth.continuous.comp (by fun_prop)
  rw [←integral_add (hi _ hc (fun v => norm_le_one _))
    (hi (fun v => 1-cutoff (v/R)) (continuous_const.sub hc) (fun v => norm_complement_le_one _))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by ring)

/-- The true compact sinh-phase estimate and the true packet exterior estimate. -/
theorem exists_bound (n : ℕ) {R : ℝ} (hR : 0<R) (hR1 : R≤1) : ∃ C : ℝ, 0<C ∧
    ∀ (a : ℝ → ℂ), ContDiff ℝ ∞ a → Integrable a → ∀ H x b Δ M : ℝ,
      0<H → |x|≤H → |2*b|≤2*H → 1≤Δ → 0≤M →
      (∀ v : ℝ, |v|≤2*R → H/2≤|x*Real.cosh v+2*b|) →
      (∀ j≤n, ∀ v : ℝ, ‖iteratedDeriv j a v‖≤M*Δ^j) →
      (∀ v : ℝ, ‖a v‖≤M/(1+Δ*|v|)^(n+2)) →
      ‖∫ v : ℝ, a v*osc x b v‖≤C*M*((Δ/H)^n+1/Δ/(1+Δ*R)^n) := by
  obtain ⟨A,hA,ha⟩ := ShortSinhNear.exists_bound n hR hR1
  obtain ⟨B,hB,hb⟩ := ShortSmallTail.exists_tail_bound n
  refine ⟨A+B,by positivity,?_⟩
  intro a hs hi H x b Δ M hH hx hbH hΔ hM hsep hj ht
  have hΔ0 : 0<Δ := by linarith
  have hr : |x/H|≤1 := by rw [abs_div,abs_of_pos hH]; exact (div_le_one hH).mpr hx
  have hc : |2*b/H|≤2 := by rw [abs_div,abs_of_pos hH]; exact (div_le_iff₀ hH).mpr (by linarith)
  have hd (v : ℝ) (hv : |v|≤2*R) : 1/2≤|(x/H)*Real.cosh v+2*b/H| := by
    rw [show (x/H)*Real.cosh v+2*b/H=(x*Real.cosh v+2*b)/H by ring,abs_div,abs_of_pos hH]
    exact (le_div_iff₀ hH).mpr (by linarith [hsep v hv])
  have hn := ha a hs H (x/H) (2*b/H) Δ M hH hr hc hΔ hM hd hj
  have hf := hb a (osc x b) Δ R M hΔ0 hR hM ht (fun v => (norm_osc x b v).le)
  simp_rw [←normalized_osc x b hH.ne'] at hn
  rw [integral_split hs.continuous hi x b R]
  apply (norm_add_le _ _).trans ((add_le_add hn hf).trans ?_)
  have hP : 0≤(Δ/H)^n := by positivity
  have hQ : 0≤1/Δ/(1+Δ*R)^n := by positivity
  calc
    _ = A*M*(Δ/H)^n+B*M*(1/Δ/(1+Δ*R)^n) := by ring
    _ ≤ (A+B)*M*(Δ/H)^n+(A+B)*M*(1/Δ/(1+Δ*R)^n) := by
      apply add_le_add <;> gcongr <;> linarith
    _ = _ := by ring

lemma slope_small {T x b v : ℝ} (hT : 0≤T) (hx : |x|≤T) (hb : |b|=T)
    (hv : Real.cosh v≤3/2) : T/2≤|x*Real.cosh v+2*b| := by
  have ht := abs_sub (x*Real.cosh v+2*b) (x*Real.cosh v)
  rw [add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos (Real.cosh_pos v),hb] at ht
  norm_num at ht
  have hp : |x| *Real.cosh v≤T*(3/2) := mul_le_mul hx hv (Real.cosh_pos v).le hT
  linarith

lemma slope_large {T x b v : ℝ} (hb : |b|=T) (hx : 4*T≤|x|) :
    |x|/2≤|x*Real.cosh v+2*b| := by
  have ht := abs_sub (x*Real.cosh v+2*b) (2*b)
  rw [add_sub_cancel_right,abs_mul,abs_mul,abs_of_pos (Real.cosh_pos v),hb] at ht
  norm_num at ht
  have hp : |x|≤|x| *Real.cosh v := le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh v)
  linarith

/-- Both nonresonant ranges, with the same T-scale gain and fixed spatial cutoff. -/
theorem exists_off_resonance_bound (n : ℕ) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hcosh : ∀ v : ℝ, |v|≤2*R → Real.cosh v≤3/2) : ∃ C : ℝ, 0<C ∧
    ∀ (a : ℝ → ℂ), ContDiff ℝ ∞ a → Integrable a → ∀ T x b Δ M : ℝ,
      0<T → |b|=T → (|x|<T ∨ 4*T< |x|) → 1≤Δ → 0≤M →
      (∀ j≤n, ∀ v : ℝ, ‖iteratedDeriv j a v‖≤M*Δ^j) →
      (∀ v : ℝ, ‖a v‖≤M/(1+Δ*|v|)^(n+2)) →
      ‖∫ v : ℝ, a v*osc x b v‖≤C*M*((Δ/T)^n+1/Δ/(1+Δ*R)^n) := by
  obtain ⟨C,hC,hb⟩ := exists_bound n hR hR1
  refine ⟨C,hC,?_⟩
  intro a hs hi T x b Δ M hT hcenter hcase hΔ hM hj ht
  have hab : |2*b|=2*T := by rw [abs_mul,hcenter]; norm_num
  rcases hcase with hsmall|hlarge
  · exact hb a hs hi T x b Δ M hT hsmall.le (by rw [hab]) hΔ hM
      (fun v hv => slope_small hT.le hsmall.le hcenter (hcosh v hv)) hj ht
  · have hx0 : 0< |x| := by linarith
    have hTx : T≤|x| := by linarith
    have h := hb a hs hi |x| x b Δ M hx0 le_rfl (by rw [hab]; linarith) hΔ hM
      (fun v _ => slope_large hcenter hlarge.le) hj ht
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hM)
    apply add_le_add _ le_rfl
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by linarith) hT hTx) n

end DirichletWeylBound.ShortSinhOscillatory
