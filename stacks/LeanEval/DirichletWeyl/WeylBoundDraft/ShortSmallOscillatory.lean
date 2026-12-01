module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallNear
import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.ShortSmallOscillatory
open ShortSmallCutoff

def osc (x b v : ℝ) : ℂ := Complex.exp (I*((x*Real.cosh v+2*b*v : ℝ) : ℂ))

lemma norm_osc (x b v : ℝ) : ‖osc x b v‖=1 := Complex.norm_exp_I_mul_ofReal _
lemma continuous_osc (x b : ℝ) : Continuous (osc x b) := by unfold osc; fun_prop

lemma near_rescale (a : ℝ → ℂ) (x b : ℝ) {R : ℝ} (hR : 0<R) :
    (∫ v : ℝ, cutoff (v/R)*a v*osc x b v) =
      (R : ℂ)*∫ u : ℝ, Complex.exp (2*I*(b*R*u : ℝ))*ShortSmallNear.amplitude a x R u := by
  let f : ℝ → ℂ := fun v => cutoff (v/R)*a v*osc x b v
  have he : (fun u => f (R*u))=fun u => Complex.exp (2*I*(b*R*u : ℝ))*ShortSmallNear.amplitude a x R u := by
    funext u
    dsimp [f,ShortSmallNear.amplitude,osc,ShortSmallCoshPhase.phase]
    rw [mul_div_cancel_left₀ _ hR.ne',← Complex.ofReal_mul,← Complex.ofReal_cosh]
    have hexp : I*((x*Real.cosh (R*u)+2*b*(R*u) : ℝ) : ℂ)=
        2*I*((b*R*u : ℝ) : ℂ)+I*(x : ℂ)*(Real.cosh (R*u) : ℂ) := by push_cast; ring
    rw [hexp,Complex.exp_add]
    ring
  have hi := Measure.integral_comp_mul_left f R
  rw [he,abs_of_pos (inv_pos.mpr hR),Complex.real_smul] at hi
  rw [hi,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hR.ne',Complex.ofReal_one,one_mul]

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
  rw [← integral_add (hi _ hc (fun v => norm_le_one _))
    (hi (fun v => 1-cutoff (v/R)) (continuous_const.sub hc) (fun v => norm_complement_le_one _))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by ring)

/-- Quantitative compact-carrier plus true exterior estimate, with all scale factors retained. -/
theorem exists_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (a : ℝ → ℂ), ContDiff ℝ ∞ a → Integrable a → ∀ b x R Δ M : ℝ,
    b≠0 → 0<R → R≤1 → 0<Δ → 0≤M →
    (∀ j≤n, ∀ v : ℝ, ‖iteratedDeriv j a v‖≤M*Δ^j) →
    (∀ v, ‖a v‖≤M/(1+Δ*|v|)^(n+2)) →
    ‖∫ v : ℝ, a v*osc x b v‖≤C*M*
      (R*((1+Δ*R+|x| *R^2)/(|b| *R))^n+1/Δ/(1+Δ*R)^n) := by
  obtain ⟨A,hA,ha⟩ := ShortSmallNear.exists_integral_bound n
  obtain ⟨B,hB,hb⟩ := ShortSmallTail.exists_tail_bound n
  refine ⟨A+B,by positivity,?_⟩
  intro a hs hi b x R Δ M hb0 hR hR1 hΔ hM hj htail
  have hnear := ha a hs b x R Δ M hb0 hR hR1 hΔ.le hM hj
  have hfar := hb a (osc x b) Δ R M hΔ hR hM htail (fun v => (norm_osc x b v).le)
  have hnear' : ‖∫ v : ℝ, cutoff (v/R)*a v*osc x b v‖≤
      R*(A*M*((1+Δ*R+|x| *R^2)/(|b| *R))^n) := by
    rw [near_rescale a x b hR,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hnear hR.le
  rw [integral_split hs.continuous hi x b R]
  apply (norm_add_le _ _).trans ((add_le_add hnear' hfar).trans ?_)
  have hp : 0≤R*((1+Δ*R+|x| *R^2)/(|b| *R))^n := by positivity
  have hq : 0≤1/Δ/(1+Δ*R)^n := by positivity
  let P := R*((1+Δ*R+|x| *R^2)/(|b| *R))^n
  let Q := 1/Δ/(1+Δ*R)^n
  calc
    _ = A*M*P+B*M*Q := by dsimp [P,Q]; ring
    _ ≤ (A+B)*M*P+(A+B)*M*Q := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : A≤A+B) hM) hp
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : B≤A+B) hM) hq
    _ = _ := by dsimp [P,Q]; ring

end DirichletWeylBound.ShortSmallOscillatory
