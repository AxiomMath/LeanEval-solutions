module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketAffineJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketFiniteJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketComplete

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GrowingPacketNearJets

open Complex Finset MeasureTheory
open GrowingPacketFiniteJets GrowingPacketAffineJets GrowingPacketElementaryJets
open scoped ContDiff

lemma density_factorization {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ u : ℝ) :
    GrowingPacketComplete.rescaledDensity χ j l m s T Δ b y₁ y₂ u =
      (2*(s : ℂ)*I*(Δ : ℂ))^j *
        ((u : ℂ)^j * (((b+Δ*u : ℝ) : ℂ)/(T : ℂ)) *
          (Real.tanh (Real.pi*(b+Δ*u)) : ℂ) * (1/(Real.cosh u : ℂ)) *
          ((y₁ : ℂ)^l*iteratedDeriv l (GL2AFEWeight.weight χ 1 (b+Δ*u)) y₁) *
          ((y₂ : ℂ)^m*iteratedDeriv m (GL2AFEWeight.weight χ 2 (b+Δ*u)) y₂)) := by
  simp only [GrowingPacketComplete.rescaledDensity,ShortPacketRescale.rescaledIntegrand,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,Complex.ofReal_mul]
  rw [show 2*(s : ℂ)*I*((Δ : ℂ)*(u : ℂ)) = (2*(s : ℂ)*I*(Δ : ℂ))*(u : ℂ) by ring,mul_pow]
  ring

lemma contDiff_rescaledDensity {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    ContDiff ℝ ∞ (GrowingPacketComplete.rescaledDensity χ j l m s T Δ b y₁ y₂) := by
  have h₁ : ContDiff ℝ ∞ (fun u : ℝ => (y₁ : ℂ)^l*iteratedDeriv l (GL2AFEWeight.weight χ 1 (b+Δ*u)) y₁) :=
    contDiff_const.mul ((GL2GammaDerivative.contDiff_mixed_weight χ 1 (by norm_num) l hy₁).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have h₂ : ContDiff ℝ ∞ (fun u : ℝ => (y₂ : ℂ)^m*iteratedDeriv m (GL2AFEWeight.weight χ 2 (b+Δ*u)) y₂) :=
    contDiff_const.mul ((GL2GammaDerivative.contDiff_mixed_weight χ 2 (by norm_num) m hy₂).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have ht : ContDiff ℝ ∞ (fun u : ℝ => (Real.tanh (Real.pi*(b+Δ*u)) : ℂ)) :=
    (contDiff_infty.mpr contDiff_tanh_pi).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hp : ContDiff ℝ ∞ (fun u : ℝ => (u : ℂ)^j) := Complex.ofRealCLM.contDiff.pow j
  have hr : ContDiff ℝ ∞ (fun u : ℝ => ((b+Δ*u : ℝ) : ℂ)/(T : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const _
  rw [funext (density_factorization χ j l m s T Δ b y₁ y₂)]
  exact contDiff_const.mul (((((hp.mul hr).mul ht).mul contDiff_sech).mul h₁).mul h₂)

/-- Actual rescaled packet derivatives near either true center have no derivative-order width loss. -/
theorem exists_near_derivative_bound (n j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ u : ℝ),
      s^2=1 → 8 ≤ T → 1 ≤ Δ → Δ ≤ T → |b|=T → 0 < y₁ → 0 < y₂ → |u| ≤ T/(2*Δ) →
      ‖iteratedDeriv n (GrowingPacketComplete.rescaledDensity χ j l m s T Δ b y₁ y₂) u‖ ≤
        C*Δ^j*CenteredExponentialMoments.base (j+1) u := by
  choose a ha hab using (fun r => exists_monomial_jet_bound r j)
  choose c hc hcb using exists_sech_jet_bound
  choose d hd hdb using exists_affine_tanh_jet_bound
  choose e he heb using (fun r => exists_affine_weight_jet_bound r 1 l (by norm_num))
  choose f hf hfb using (fun r => exists_affine_weight_jet_bound r 2 m (by norm_num))
  obtain ⟨P,hP,hPa⟩ := exists_initial_segment_constant a n
  obtain ⟨S,hS,hSc⟩ := exists_initial_segment_constant c n
  obtain ⟨Q,hQ,hQd⟩ := exists_initial_segment_constant d n
  obtain ⟨E,hE,hEe⟩ := exists_initial_segment_constant e n
  obtain ⟨F,hF,hFf⟩ := exists_initial_segment_constant f n
  obtain ⟨L,hL,hprod⟩ := exists_mul_constant n
  refine ⟨2^j*L^5*P*Q*S*E*F,by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ u hs hT hΔ hΔT hb hy₁ hy₂ hu
  have hT0 : 0 < T := by linarith
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨ht,hthalf⟩ := near_height hT hΔ hb hu
  have hΔt : Δ ≤ 2*|b+Δ*u| := by linarith
  let p : ℝ → ℂ := fun x => (x : ℂ)^j
  let r : ℝ → ℂ := fun x => ((b+Δ*x : ℝ) : ℂ)/(T : ℂ)
  let z : ℝ → ℂ := fun x => (Real.tanh (Real.pi*(b+Δ*x)) : ℂ)
  let w : ℝ → ℂ := fun x => 1/(Real.cosh x : ℂ)
  let v₁ : ℝ → ℂ := fun x => (y₁ : ℂ)^l*iteratedDeriv l (GL2AFEWeight.weight χ 1 (b+Δ*x)) y₁
  let v₂ : ℝ → ℂ := fun x => (y₂ : ℂ)^m*iteratedDeriv m (GL2AFEWeight.weight χ 2 (b+Δ*x)) y₂
  have hp : ContDiffAt ℝ n p u := (Complex.ofRealCLM.contDiff.pow j).contDiffAt
  have hr : ContDiffAt ℝ n r u :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const (T : ℂ)).contDiffAt
  have hz : ContDiffAt ℝ n z u := ((contDiff_tanh_pi n).comp
    (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt
  have hw : ContDiffAt ℝ n w u := (contDiff_sech.of_le (by simp)).contDiffAt
  have hv₁ : ContDiffAt ℝ n v₁ u := (contDiff_const.mul
    (((GL2GammaDerivative.contDiff_mixed_weight χ 1 (by norm_num) l hy₁).of_le (by simp)).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))).contDiffAt
  have hv₂ : ContDiffAt ℝ n v₂ u := (contDiff_const.mul
    (((GL2GammaDerivative.contDiff_mixed_weight χ 2 (by norm_num) m hy₂).of_le (by simp)).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))).contDiffAt
  have bp : JetBound n p u (P*(1+|u|)^j) := fun i hi => (hab i u).trans
    (mul_le_mul_of_nonneg_right (hPa i hi) (by positivity))
  have br : JetBound n r u (1+|u|) := fun i _ => norm_iteratedDeriv_affine_ratio i hT0 hΔ0.le hΔT hb.le u
  have bz : JetBound n z u Q := fun i hi => (hdb i b Δ u hΔ0.le (by linarith) hΔt).trans (hQd i hi)
  have bw : JetBound n w u (S*Real.exp (-|u|)) := fun i hi => (hcb i u).trans
    (mul_le_mul_of_nonneg_right (hSc i hi) (Real.exp_pos _).le)
  have bv₁ : JetBound n v₁ u E := fun i hi => (heb i q χ b Δ u y₁ hΔ0.le ht hΔt hy₁).trans (hEe i hi)
  have bv₂ : JetBound n v₂ u F := fun i hi => (hfb i q χ b Δ u y₂ hΔ0.le ht hΔt hy₂).trans (hFf i hi)
  have hpr := hprod p r u _ _ hp hr (by positivity) (by positivity) bp br
  have hprz := hprod (fun x => p x*r x) z u _ _ (hp.mul hr) hz (by positivity) hQ.le hpr bz
  have hprzw := hprod (fun x => (p x*r x)*z x) w u _ _ ((hp.mul hr).mul hz) hw
    (by positivity) (by positivity) hprz bw
  have hprzwv := hprod (fun x => ((p x*r x)*z x)*w x) v₁ u _ _ (((hp.mul hr).mul hz).mul hw) hv₁
    (by positivity) hE.le hprzw bv₁
  have hwhole := hprod (fun x => (((p x*r x)*z x)*w x)*v₁ x) v₂ u _ _
    ((((hp.mul hr).mul hz).mul hw).mul hv₁) hv₂ (by positivity) hF.le hprzwv bv₂
  have hdensity : GrowingPacketComplete.rescaledDensity χ j l m s T Δ b y₁ y₂ =
      fun x : ℝ => (2*(s : ℂ)*I*(Δ : ℂ))^j * (((((p x*r x)*z x)*w x)*v₁ x)*v₂ x) := by
    funext x
    rw [density_factorization]
  have habs : |s|=1 := by nlinarith [sq_abs s,abs_nonneg s]
  have hcoeff : ‖(2*(s : ℂ)*I*(Δ : ℂ))^j‖ = 2^j*Δ^j := by
    simp only [norm_pow,norm_mul,Complex.norm_ofNat,norm_I,Complex.norm_real,Real.norm_eq_abs,
      habs,abs_of_pos hΔ0,mul_pow,one_pow,mul_one]
  rw [hdensity,iteratedDeriv_const_mul_field,norm_mul,hcoeff]
  exact (mul_le_mul_of_nonneg_left (hwhole n le_rfl) (by positivity : 0 ≤ 2^j*Δ^j)).trans_eq (by
    dsimp [CenteredExponentialMoments.base]
    simp only [pow_succ]
    ring)

end DirichletWeylBound.GrowingPacketNearJets
