module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselCuspJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselSmoothSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourierBesselCuspDecay

open Set Filter Asymptotics FourierBesselSmoothSynthesis EisensteinSpatialKernel
open scoped Topology

/-- A summable frequency majorant with a common exponential height factor. -/
lemma summable_halfRay_bounds (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) (h k : ℕ) :
    ∃ M : ℤ → ℝ, Summable M ∧ (∀ n, 0 ≤ M n) ∧
      ∀ n p, 1 ≤ p.2 → ‖weightedJet ν c n h k p‖ ≤ M n*Real.exp (-(Real.pi/4)*p.2) := by
  obtain ⟨C,hC,hcoef⟩ := hc (Real.pi/4) (by positivity)
  obtain ⟨D,hD,hjet⟩ := FourierBesselCuspJets.norm_mixedJet_halfRay ν h k
  refine ⟨fun n : ℤ => (C*D)*|(n : ℝ)|^(h+k)*Real.exp (-(Real.pi/4)*|(n : ℝ)|),
    by simpa only [mul_assoc] using
      (BesselKFourierDecay.summable_int_pow_mul_exp (h+k) (by positivity : 0 < Real.pi/4)).mul_left (C*D),
    fun _ => by positivity, ?_⟩
  intro n p hp
  by_cases hn : n=0
  · simp only [weightedJet,ite_eq_left hn,norm_zero]
    positivity
  · simp only [weightedJet,ite_eq_right hn,norm_mul]
    calc
      _ ≤ (C*Real.exp ((Real.pi/4)*|(n : ℝ)|))*
          (D*|(n : ℝ)|^(h+k)*Real.exp (-(Real.pi/2)*|(n : ℝ)|)*Real.exp (-(Real.pi/4)*p.2)) :=
        mul_le_mul (hcoef n) (hjet n hn p hp) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (C*Real.exp ((Real.pi/4)*|(n : ℝ)|))*
          (D*|(n : ℝ)|^(h+k)*Real.exp (-(Real.pi/2)*|(n : ℝ)|)*Real.exp (-(Real.pi/4)*p.2)) =
          ((C*D)*|(n : ℝ)|^(h+k))*(Real.exp ((Real.pi/4)*|(n : ℝ)|)*Real.exp (-(Real.pi/2)*|(n : ℝ)|))*
            Real.exp (-(Real.pi/4)*p.2) by ring, ← Real.exp_add]
        congr 3
        ring

/-- Every mixed-jet series decays exponentially on the full cusp, uniformly in all x. -/
theorem norm_seriesJet_exp_decay (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) (h k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ y →
      ‖seriesJet ν c h k (x,y)‖ ≤ C*Real.exp (-(Real.pi/4)*y) := by
  obtain ⟨M,hM,hM0,hbound⟩ := summable_halfRay_bounds ν hc h k
  have hm : 0 ≤ ∑' n, M n := tsum_nonneg hM0
  refine ⟨(∑' n, M n)+1, add_pos_of_nonneg_of_pos hm zero_lt_one, fun x y hy => ?_⟩
  exact (tsum_of_norm_bounded (hM.hasSum.mul_right (Real.exp (-(Real.pi/4)*y)))
    (fun n => hbound n (x,y) hy)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)

/-- Every genuine mixed partial of the synthesis has the same exponential cusp rate. -/
theorem norm_mixed_iteratedDeriv_exp_decay (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c)
    (h k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ y →
      ‖iteratedDeriv h (fun u => iteratedDeriv k (fun v => synthesis ν c (u,v)) y) x‖ ≤
        C*Real.exp (-(Real.pi/4)*y) := by
  obtain ⟨C,hC,hb⟩ := norm_seriesJet_exp_decay ν hc h k
  refine ⟨C,hC,fun x y hy => ?_⟩
  rw [mixed_iteratedDeriv_synthesis ν hc h k x (lt_of_lt_of_le zero_lt_one hy)]
  exact hb x y hy

/-- Every mixed-jet vertical axis is continuous on the whole positive half-line. -/
theorem continuousOn_seriesJet_axis (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c)
    (h k : ℕ) (x : ℝ) : ContinuousOn (fun y => seriesJet ν c h k (x,y)) (Ioi 0) :=
  (contDiffOn_seriesJet ν hc h k).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => hy)

/-- Fixed positive exponential rate, suitable for Mellin convergence. -/
theorem isBigO_seriesJet_axis (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c)
    (h k : ℕ) (x : ℝ) :
    (fun y => seriesJet ν c h k (x,y)) =O[atTop] (fun y : ℝ => Real.exp (-(Real.pi/4)*y)) := by
  obtain ⟨C,_hC,hb⟩ := norm_seriesJet_exp_decay ν hc h k
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hb x y hy

end DirichletWeylBound.FourierBesselCuspDecay
