module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselSpatialJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.FourierBesselAllJets

open Complex Set Filter BesselKSpatialJets FourierBesselSpatialJets EisensteinSpatialKernel
open scoped Topology ContDiff

/-- Genuine derivatives of a height power times K, with all shifted orders retained. -/
def radialJet : ℕ → ℂ → ℂ → ℝ → ℝ → ℂ
  | 0, ν, r, A, y => heightPower r y * BesselK.K ν (A*y)
  | k+1, ν, r, A, y => r*radialJet k ν (r-1) A y -
      (A : ℂ)/2*(radialJet k (ν+1) r A y + radialJet k (ν-1) r A y)

lemma hasDerivAt_radialJet (k : ℕ) (ν r : ℂ) {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    HasDerivAt (radialJet k ν r A) (radialJet (k+1) ν r A y) y := by
  induction k generalizing ν r with
  | zero =>
    have hK := (BesselK.hasDerivAt_K_x ν (mul_pos hA hy)).scomp y
      ((hasDerivAt_id y).const_mul A)
    refine ((hasDerivAt_heightPower r hy).mul hK).congr_deriv ?_
    simp only [radialJet,Function.comp_apply,real_smul]; ring_nf
  | succ k ih =>
    exact ((ih ν (r-1)).const_mul r).sub (((ih (ν+1) r).add (ih (ν-1) r)).const_mul _)

lemma iteratedDeriv_radial (k : ℕ) (ν : ℂ) {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    iteratedDeriv k (radial ν A) y = radialJet k ν (1/2) A y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k (radial ν A) =ᶠ[𝓝 y] radialJet k ν (1/2) A := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using ih hz
    rw [he.deriv_eq]
    exact (hasDerivAt_radialJet k ν (1/2) hA hy).deriv

lemma norm_radialJet_exp_decay (k : ℕ) (ν r : ℂ) {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ y∈Icc a b,
      ‖radialJet k ν r (2*Real.pi*N) y‖ ≤ C*N^k*Real.exp (-(Real.pi*a)*N) := by
  induction k generalizing ν r with
  | zero =>
    obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image
      (((continuousOn_heightPower r).mono (fun _ hy => ha.trans_le hy.1)).norm :
        ContinuousOn (fun y => ‖heightPower r y‖) (Icc a b))
    obtain ⟨C,hC,hK⟩ := BesselKFourierDecay.norm_K_exp_decay
      (by positivity : 0 < 2*Real.pi*a) |ν.re|
    refine ⟨|L| *C,by positivity,fun N hN y hy => ?_⟩
    have hN0 : 0 ≤ N := by linarith
    have hy0 : 0 ≤ y := (ha.trans_le hy.1).le
    have harg : 2*Real.pi*a ≤ (2*Real.pi*N)*y := by
      have hh := mul_le_mul hN hy.1 ha.le hN0
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*Real.pi by positivity)]
    have he : Real.exp (-((2*Real.pi*N)*y)/2) ≤ Real.exp (-(Real.pi*a)*N) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hy.1 (mul_nonneg Real.pi_pos.le hN0)]
    simp only [radialJet,norm_mul,pow_zero,mul_one]
    calc
      _ ≤ |L| *(C*Real.exp (-((2*Real.pi*N)*y)/2)) :=
        mul_le_mul ((hL ⟨y,hy,rfl⟩).trans (le_abs_self L)) (hK _ harg ν le_rfl)
          (norm_nonneg _) (abs_nonneg _)
      _ ≤ |L| * (C*Real.exp (-(Real.pi*a)*N)) := by gcongr
      _ = _ := by ring
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih ν (r-1)
    obtain ⟨D,hD,h'⟩ := ih (ν+1) r
    obtain ⟨E,hE,h''⟩ := ih (ν-1) r
    refine ⟨‖r‖*C+Real.pi*(D+E),by positivity,fun N hN y hy => ?_⟩
    have hN0 : 0 ≤ N := by linarith
    have hp : N^k ≤ N^(k+1) := by rw [pow_succ]; nlinarith [pow_nonneg hN0 k]
    have hfreq : ‖((2*Real.pi*N : ℝ) : ℂ)/2‖ = Real.pi*N := by
      simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*N),Complex.norm_ofNat]
      ring
    calc
      _ ≤ ‖r*radialJet k ν (r-1) (2*Real.pi*N) y‖+
          ‖((2*Real.pi*N : ℝ) : ℂ)/2*(radialJet k (ν+1) r (2*Real.pi*N) y+
            radialJet k (ν-1) r (2*Real.pi*N) y)‖ := norm_sub_le _ _
      _ ≤ ‖r‖*(C*N^k*Real.exp (-(Real.pi*a)*N))+
          (Real.pi*N)*((D*N^k*Real.exp (-(Real.pi*a)*N))+(E*N^k*Real.exp (-(Real.pi*a)*N))) := by
        simp only [norm_mul,hfreq]
        gcongr
        · exact h N hN y hy
        · exact (norm_add_le _ _).trans (add_le_add (h' N hN y hy) (h'' N hN y hy))
      _ ≤ ‖r‖*(C*N^(k+1)*Real.exp (-(Real.pi*a)*N))+
          (Real.pi*N)*((D*N^k*Real.exp (-(Real.pi*a)*N))+(E*N^k*Real.exp (-(Real.pi*a)*N))) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- Actual mixed jets, horizontal order h and vertical order k. -/
def mixedJet (n : ℤ) (ν : ℂ) (h k : ℕ) (p : Plane) : ℂ :=
  omega n ^ h * PoincareFourier.phase ((n : ℝ)*p.1) *
    radialJet k ν (1/2) (frequency n) p.2

lemma mixedJet_zero (n : ℤ) (ν : ℂ) (p : Plane) :
    mixedJet n ν 0 0 p = PoincareFourier.phase ((n : ℝ)*p.1) * radial ν (frequency n) p.2 := by
  simp [mixedJet,radialJet,radial]

lemma hasFDerivAt_mixedJet {n : ℤ} (hn : n ≠ 0) (ν : ℂ) (h k : ℕ)
    {p : Plane} (hp : 0 < p.2) :
    HasFDerivAt (mixedJet n ν h k)
      (gradient (mixedJet n ν (h+1) k p) (mixedJet n ν h (k+1) p)) p := by
  have hd := hasFDerivAt_separated ((hasDerivAt_phase n p.1).const_mul (omega n ^ h))
    (hasDerivAt_radialJet k ν (1/2) (frequency_pos hn) hp)
  convert hd using 1
  · rfl
  · apply ContinuousLinearMap.ext; intro w
    simp only [gradient_apply,mixedJet,pow_succ]
    ring

lemma norm_mixedJet_exp_decay (ν : ℂ) (h k : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, n ≠ 0 → ∀ p : Plane, p.2∈Icc a b →
      ‖mixedJet n ν h k p‖ ≤ C*|(n : ℝ)|^(h+k)*Real.exp (-(Real.pi*a)*|(n : ℝ)|) := by
  obtain ⟨C,hC,hbound⟩ := norm_radialJet_exp_decay k ν (1/2) (b := b) ha
  refine ⟨(2*Real.pi)^h*C,by positivity,fun n hn p hp => ?_⟩
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  simp only [mixedJet,norm_mul,norm_pow,norm_omega,PoincareFourier.norm_phase,mul_one]
  calc
    _ ≤ frequency n ^ h * (C*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|)) :=
      mul_le_mul_of_nonneg_left (hbound _ hn1 _ hp) (by unfold frequency; positivity)
    _ = _ := by simp only [frequency,mul_pow,pow_add]; ring

end DirichletWeylBound.FourierBesselAllJets
