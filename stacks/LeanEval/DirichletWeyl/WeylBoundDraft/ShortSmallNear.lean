module

import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallProductJets
import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPartialIBP
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCoshPhase

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.ShortSmallNear
open ShortSmallCutoff ShortSmallCoshPhase ShortSmallProductJets

def amplitude (a : ℝ → ℂ) (x R u : ℝ) : ℂ := cutoff u*a (R*u)*phase x R (u : ℂ)

lemma smooth_amplitude {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (x R : ℝ) :
    ContDiff ℝ ∞ (amplitude a x R) :=
  (smooth.mul (ha.comp (by fun_prop))).mul (contDiff_phase x R)

lemma support_amplitude (a : ℝ → ℂ) (x R : ℝ) : Function.support (amplitude a x R) ⊆ Icc (-2 : ℝ) 2 := by
  intro u hu
  apply support_subset
  intro hz
  apply hu
  simp only [amplitude,hz,zero_mul]

lemma exists_amplitude_jet_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (a : ℝ → ℂ), ContDiff ℝ ∞ a → ∀ x R Δ M : ℝ,
    0<R → R≤1 → 0≤Δ → 0≤M →
    (∀ j≤n, ∀ v : ℝ, ‖iteratedDeriv j a v‖≤M*Δ^j) →
    ∀ j≤n, ∀ u : ℝ, |u|≤2 →
      ‖iteratedDeriv j (amplitude a x R) u‖≤C*M*(1+Δ*R+|x| *R^2)^j := by
  obtain ⟨D,hD,hd⟩ := exists_derivative_bound n
  obtain ⟨L,hL,hl⟩ := exists_product_constant n
  let E : ℝ := (n.factorial : ℝ)*Real.exp (3*Real.cosh 3)
  have hE : 0<E := by dsimp [E]; positivity
  refine ⟨L*L*D*E,by positivity,?_⟩
  intro a ha x R Δ M hR hR1 hΔ hM hb j hj u hu
  let K : ℝ := 1+Δ*R+|x| *R^2
  have hK : 1≤K := by dsimp [K]; nlinarith [mul_nonneg hΔ hR.le,mul_nonneg (abs_nonneg x) (sq_nonneg R)]
  have hDR : Δ*R≤K := by dsimp [K]; nlinarith [mul_nonneg (abs_nonneg x) (sq_nonneg R)]
  have hXR : 1+|x| *R^2≤K := by dsimp [K]; linarith [mul_nonneg hΔ hR.le]
  have has : ContDiff ℝ ∞ (fun v => a (R*v)) := ha.comp (by fun_prop)
  have hcut : ∀ i≤n, ‖iteratedDeriv i cutoff u‖≤D*K^i := by
    intro i hi
    exact (hd i hi u).trans (le_mul_of_one_le_right hD.le (one_le_pow₀ hK))
  have hscale : ∀ i≤n, ‖iteratedDeriv i (fun v => a (R*v)) u‖≤M*K^i := by
    intro i hi
    rw [iteratedDeriv_comp_const_smul (ha.of_le (by simp)) R,norm_smul,Real.norm_eq_abs,abs_pow,abs_of_pos hR]
    calc
      _ ≤ R^i*(M*Δ^i) := mul_le_mul_of_nonneg_left (hb i hi (R*u)) (by positivity)
      _ = M*(Δ*R)^i := by rw [mul_pow]; ring
      _ ≤ M*K^i := by gcongr
  have hphase : ∀ i≤n, ‖iteratedDeriv i (fun v : ℝ => phase x R (v : ℂ)) u‖≤E*K^i := by
    intro i hi
    apply (norm_iteratedDeriv_phase i hR.le hR1 hu).trans
    have hfac : (i.factorial : ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_le hi
    dsimp [E]
    gcongr
  have hfirst := hl cutoff (fun v => a (R*v)) smooth has u D M K hD.le hM hK hcut hscale
  have hsecond := hl (fun v => cutoff v*a (R*v)) (fun v : ℝ => phase x R (v : ℂ))
    (smooth.mul has) (contDiff_phase x R) u (L*D*M) E K (by positivity) hE.le hK hfirst hphase j hj
  exact hsecond.trans_eq (by dsimp [amplitude,K]; ring)

/-- Actual repeated IBP against the linear carrier; the nonlinear cosh factor remains in the amplitude. -/
theorem exists_integral_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (a : ℝ → ℂ), ContDiff ℝ ∞ a → ∀ b x R Δ M : ℝ,
    b≠0 → 0<R → R≤1 → 0≤Δ → 0≤M →
    (∀ j≤n, ∀ v : ℝ, ‖iteratedDeriv j a v‖≤M*Δ^j) →
    ‖∫ u : ℝ, Complex.exp (2*I*(b*R*u : ℝ))*amplitude a x R u‖≤
      C*M*((1+Δ*R+|x| *R^2)/(|b| *R))^n := by
  obtain ⟨D,hD,hd⟩ := exists_amplitude_jet_bound n
  let C := 6*CompactPartialIBP.jetConstant n 0 1*D+1
  have hc := CompactPartialIBP.jetConstant_nonneg n 0 (by norm_num : (0:ℝ)≤1)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a ha b x R Δ M hb hR hR1 hΔ hM hbound
  let K := 1+Δ*R+|x| *R^2
  have hK : 1≤K := by dsimp [K]; nlinarith [mul_nonneg hΔ hR.le,mul_nonneg (abs_nonneg x) (sq_nonneg R)]
  have hraw := CompactPartialIBP.norm_integral_le n (2*b*R) 1 1 (D*M*K^n)
    (by norm_num : (-2:ℝ)≤2) (φ := id) (w := fun _ => (1:ℂ)) (a := amplitude a x R)
    contDiff_id contDiff_const (smooth_amplitude ha x R) (support_amplitude a x R)
    (by norm_num) (by positivity)
    (fun j _ u _ => by rw [iteratedDeriv_const]; split_ifs <;> norm_num)
    (fun j hj u hu => (hd a ha x R Δ M hR hR1 hΔ hM hbound j hj u (abs_le.mpr hu)).trans
      (by gcongr))
    (fun u _ => by simp) (by simp [hb,hR.ne'])
  have he : (∫ u : ℝ, Complex.exp (2*I*(b*R*u : ℝ))*amplitude a x R u)=
      CompactPartialIBP.J 0 (2*b*R) id (fun _ => 1) (amplitude a x R) := by
    unfold CompactPartialIBP.J CompactPartialIBP.osc
    apply integral_congr_ae
    filter_upwards [] with u
    simp only [CompactPartialIBP.jet,id_eq]
    congr 2
    push_cast
    ring
  rw [he]
  have hraw' : ‖CompactPartialIBP.J 0 (2*b*R) id (fun _ => 1) (amplitude a x R)‖ ≤
      (6*CompactPartialIBP.jetConstant n 0 1*D*M*K^n)/|2*b*R*1|^n := hraw.trans_eq (by ring)
  apply hraw'.trans
  have hden : 0 < |b| *R := mul_pos (abs_pos.mpr hb) hR
  have habs : |2*b*R*1|=2*(|b| *R) := by rw [mul_one,abs_mul,abs_mul,abs_of_pos hR]; norm_num; ring
  rw [habs]
  calc
    _ ≤ (6*CompactPartialIBP.jetConstant n 0 1*D*M*K^n)/(|b| *R)^n := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hden.le (show |b| *R≤2*(|b| *R) by linarith) n)
    _ ≤ C*M*(K/(|b| *R))^n := by
      rw [div_pow]
      have hC : 6*CompactPartialIBP.jetConstant n 0 1*D≤C := by dsimp [C]; linarith
      calc
        _ = (6*CompactPartialIBP.jetConstant n 0 1*D)*(M*(K^n/(|b| *R)^n)) := by ring
        _ ≤ C*(M*(K^n/(|b| *R)^n)) := mul_le_mul_of_nonneg_right hC (by positivity)
        _ = _ := by ring

end DirichletWeylBound.ShortSmallNear
