module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialHalfRaySplit
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselAllJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourierBesselCuspJets

open Complex BesselKSpatialJets FourierBesselSpatialJets FourierBesselAllJets EisensteinSpatialKernel

lemma norm_heightPower_le {r : ℂ} (hr : r.re ≤ 1) {y : ℝ} (hy : 1 ≤ y) :
    ‖heightPower r y‖ ≤ y := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  rw [heightPower,norm_cpow_eq_rpow_re_of_pos hy0]
  exact (Real.rpow_le_rpow_of_exponent_le hy hr).trans_eq (Real.rpow_one y)

/-- All actual radial derivatives keep a single linear height loss on the full cusp. -/
theorem norm_radialJet_halfRay (k : ℕ) (ν r : ℂ) (hr : r.re ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ y : ℝ, 1 ≤ y →
      ‖radialJet k ν r (2*Real.pi*N) y‖ ≤ C*N^k*y*Real.exp (-Real.pi*N*y) := by
  induction k generalizing ν r with
  | zero =>
    obtain ⟨C,hC,hK⟩ := BesselKFourierDecay.norm_K_exp_decay
      (by positivity : 0 < 2*Real.pi) |ν.re|
    refine ⟨C,hC,fun N hN y hy => ?_⟩
    have hN0 : 0 ≤ N := le_trans zero_le_one hN
    have harg : 2*Real.pi ≤ (2*Real.pi*N)*y := by
      have hh := mul_le_mul hN hy zero_le_one hN0
      simpa only [mul_one,mul_assoc] using
        mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*Real.pi by positivity)
    simp only [radialJet,norm_mul,pow_zero,mul_one]
    calc
      _ ≤ y*(C*Real.exp (-((2*Real.pi*N)*y)/2)) :=
        mul_le_mul (norm_heightPower_le hr hy) (hK _ harg ν le_rfl) (norm_nonneg _)
          (le_trans zero_le_one hy)
      _ = _ := by
        rw [show -((2*Real.pi*N)*y)/2 = -Real.pi*N*y by ring]
        ring
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih ν (r-1) (by simp only [sub_re,one_re]; linarith)
    obtain ⟨D,hD,h'⟩ := ih (ν+1) r hr
    obtain ⟨E,hE,h''⟩ := ih (ν-1) r hr
    refine ⟨‖r‖*C+Real.pi*(D+E),by positivity,fun N hN y hy => ?_⟩
    have hN0 : 0 ≤ N := le_trans zero_le_one hN
    have hy0 : 0 ≤ y := le_trans zero_le_one hy
    have hp : N^k ≤ N^(k+1) := by
      simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left hN (pow_nonneg hN0 k)
    have hfreq : ‖((2*Real.pi*N : ℝ) : ℂ)/2‖ = Real.pi*N := by
      simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*N),Complex.norm_ofNat]
      ring
    calc
      _ ≤ ‖r*radialJet k ν (r-1) (2*Real.pi*N) y‖+
          ‖((2*Real.pi*N : ℝ) : ℂ)/2*(radialJet k (ν+1) r (2*Real.pi*N) y+
            radialJet k (ν-1) r (2*Real.pi*N) y)‖ := norm_sub_le _ _
      _ ≤ ‖r‖*(C*N^k*y*Real.exp (-Real.pi*N*y))+
          (Real.pi*N)*((D*N^k*y*Real.exp (-Real.pi*N*y))+(E*N^k*y*Real.exp (-Real.pi*N*y))) := by
        simp only [norm_mul,hfreq]
        gcongr
        · exact h N hN y hy
        · exact (norm_add_le _ _).trans (add_le_add (h' N hN y hy) (h'' N hN y hy))
      _ ≤ ‖r‖*(C*N^(k+1)*y*Real.exp (-Real.pi*N*y))+
          (Real.pi*N)*((D*N^k*y*Real.exp (-Real.pi*N*y))+(E*N^k*y*Real.exp (-Real.pi*N*y))) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- Exponential decay of every mixed Fourier–Bessel mode jet, uniformly in all horizontal positions. -/
theorem norm_mixedJet_halfRay (ν : ℂ) (h k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, n ≠ 0 → ∀ p : Plane, 1 ≤ p.2 →
      ‖mixedJet n ν h k p‖ ≤
        C*|(n : ℝ)|^(h+k)*Real.exp (-(Real.pi/2)*|(n : ℝ)|)*Real.exp (-(Real.pi/4)*p.2) := by
  obtain ⟨C,hC,hbound⟩ := norm_radialJet_halfRay k ν (1/2) (by norm_num)
  refine ⟨(2*Real.pi)^h*C*(4/Real.pi),by positivity,fun n hn p hp => ?_⟩
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  simp only [mixedJet,norm_mul,norm_pow,norm_omega,PoincareFourier.norm_phase,mul_one]
  calc
    _ ≤ frequency n ^ h * (C*|(n : ℝ)|^k*p.2*Real.exp (-Real.pi*|(n : ℝ)| *p.2)) :=
      mul_le_mul_of_nonneg_left (hbound _ hn1 _ hp) (by unfold frequency; positivity)
    _ = ((2*Real.pi)^h*C*|(n : ℝ)|^(h+k))*(p.2*Real.exp (-Real.pi*|(n : ℝ)| *p.2)) := by
      simp only [frequency,mul_pow,pow_add]; ring
    _ ≤ ((2*Real.pi)^h*C*|(n : ℝ)|^(h+k))*
        ((4/Real.pi)*Real.exp (-(Real.pi/2)*|(n : ℝ)|)*Real.exp (-(Real.pi/4)*p.2)) :=
      mul_le_mul_of_nonneg_left (ExponentialHalfRaySplit.linear_split Real.pi_pos hn1 hp) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.FourierBesselCuspJets
