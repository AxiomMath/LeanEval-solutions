module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselSpatialJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinCuspModes

open Complex BesselKSpatialJets BesselKSpatialBounds FourierBesselSpatialJets EisensteinSpatialKernel

/-- The three half-integral powers grow at most linearly on the full positive half-ray. -/
theorem heightJet_halfRay {Y : ℝ} (hY : 0 < Y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y : ℝ, Y ≤ y → ∀ j : Fin 3, ‖heightJet j y‖ ≤ L*(1+y) := by
  obtain ⟨L,hL,h⟩ := compact_height_bound (b := 1) hY
  refine ⟨max L 1,by positivity,?_⟩
  intro y hy j
  have hy0 : 0 < y := hY.trans_le hy
  by_cases hy1 : 1 ≤ y
  · have hj : (1/2-(j.val : ℂ)).re ≤ 1 := by simp; have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _; linarith
    have hb : ‖heightJet j y‖ ≤ y := by
      rw [heightJet,heightPower,norm_cpow_eq_rpow_re_of_pos hy0]
      exact (Real.rpow_le_rpow_of_exponent_le hy1 hj).trans_eq (Real.rpow_one y)
    apply hb.trans
    nlinarith [le_max_right L 1]
  · apply (h j y ⟨hy,le_of_not_ge hy1⟩).trans
    nlinarith [le_max_left L 1,le_max_right L 1]

/-- A linear factor costs only one quarter of the available exponential decay. -/
theorem linear_mul_exp_le {y : ℝ} (hy : 0 ≤ y) :
    (1+y)*Real.exp (-Real.pi*y/2) ≤ (1+4/Real.pi)*Real.exp (-Real.pi*y/4) := by
  have he : 1+Real.pi*y/4 ≤ Real.exp (Real.pi*y/4) := by
    linarith [Real.add_one_le_exp (Real.pi*y/4)]
  have hexp : 1 ≤ Real.exp (Real.pi*y/4) := Real.one_le_exp_iff.mpr (by positivity)
  have hlin : 1+y ≤ (1+4/Real.pi)*Real.exp (Real.pi*y/4) := by
    have hp := Real.pi_pos
    have hye : y ≤ (4/Real.pi)*Real.exp (Real.pi*y/4) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hp).mpr
      nlinarith
    nlinarith
  apply (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- The full half-ray Bessel decay is split into an integer majorant and a height majorant. -/
theorem cusp_exponential_split {Y N y : ℝ} (hY : 0 < Y) (hN : 1 ≤ N) (hy : Y ≤ y) :
    (1+y)*Real.exp (-((2*Real.pi*N)*y)/2) ≤
      (1+4/Real.pi)*Real.exp (-(Real.pi*Y/2)*N)*Real.exp (-Real.pi*y/4) := by
  have hy0 : 0 ≤ y := (hY.trans_le hy).le
  have he : Real.exp (-((2*Real.pi*N)*y)/2) ≤
      Real.exp (-(Real.pi*Y/2)*N)*Real.exp (-Real.pi*y/2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hNy := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ N)
    have hny := mul_le_mul_of_nonneg_right hN hy0
    nlinarith [mul_le_mul_of_nonneg_left hNy Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hny Real.pi_pos.le]
  calc
    _ ≤ (1+y)*(Real.exp (-(Real.pi*Y/2)*N)*Real.exp (-Real.pi*y/2)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = Real.exp (-(Real.pi*Y/2)*N)*((1+y)*Real.exp (-Real.pi*y/2)) := by ring
    _ ≤ Real.exp (-(Real.pi*Y/2)*N)*((1+4/Real.pi)*Real.exp (-Real.pi*y/4)) :=
      mul_le_mul_of_nonneg_left (linear_mul_exp_le hy0) (Real.exp_pos _).le
    _ = _ := by ring

/-- All true radial jets decay exponentially on the unbounded cusp, uniformly in the order strip. -/
theorem cusp_radial_jets {Y : ℝ} (hY : 0 < Y) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ ν : ℂ, |ν.re| ≤ R →
      ∀ y : ℝ, Y ≤ y → ∀ j : Fin 3,
        ‖radialJet ν (2*Real.pi*N) y j‖ ≤
          C*N^2*Real.exp (-(Real.pi*Y/2)*N)*Real.exp (-Real.pi*y/4) := by
  obtain ⟨L,hL,hp⟩ := heightJet_halfRay hY
  obtain ⟨B,hB,hK⟩ := uniform_K_jets (by positivity : 0 < 2*Real.pi*Y) R
  refine ⟨L*B*(1+2*Real.pi)^2*(1+4/Real.pi),by positivity,?_⟩
  intro N hN ν hν y hy j
  have hN0 : 0 ≤ N := by linarith
  have hy0 : 0 ≤ y := (hY.trans_le hy).le
  have harg : 2*Real.pi*Y ≤ (2*Real.pi*N)*y := by
    have hny := mul_le_mul_of_nonneg_right hN hy0
    nlinarith [mul_le_mul_of_nonneg_left hny (show 0 ≤ 2*Real.pi by positivity),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*Real.pi by positivity)]
  obtain ⟨h0,h1,h2⟩ := hK _ harg ν hν
  have hpow : (1+2*Real.pi*N)^2 ≤ ((1+2*Real.pi)*N)^2 := by gcongr; nlinarith
  apply (norm_radialJet_le ν (by positivity) (show 0 ≤ L*(1+y) by positivity)
    (by positivity) (hp y hy) h0 h1 h2 j).trans
  calc
    _ ≤ (L*(1+y))*(B*Real.exp (-((2*Real.pi*N)*y)/2))*((1+2*Real.pi)*N)^2 := by gcongr
    _ = L*B*(1+2*Real.pi)^2*N^2*((1+y)*Real.exp (-((2*Real.pi*N)*y)/2)) := by ring
    _ ≤ L*B*(1+2*Real.pi)^2*N^2*((1+4/Real.pi)*Real.exp (-(Real.pi*Y/2)*N)*Real.exp (-Real.pi*y/4)) :=
      mul_le_mul_of_nonneg_left (cusp_exponential_split hY hN hy) (by positivity)
    _ = _ := by ring

theorem cusp_mode_jets {Y : ℝ} (hY : 0 < Y) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, n ≠ 0 → ∀ ν : ℂ, |ν.re| ≤ R →
      ∀ p : Plane, Y ≤ p.2 → ∀ j : Fin 6,
        ‖modeJet n ν j p‖ ≤ C*|(n : ℝ)|^4*Real.exp (-(Real.pi*Y/2)*|(n : ℝ)|)*Real.exp (-Real.pi*p.2/4) := by
  obtain ⟨C,hC,h⟩ := cusp_radial_jets hY R
  refine ⟨C*(1+2*Real.pi)^2,by positivity,?_⟩
  intro n hn ν hν p hp j
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hb0 := h |(n : ℝ)| hn1 ν hν p.2 hp 0
  have hb1 := h |(n : ℝ)| hn1 ν hν p.2 hp 1
  have hb2 := h |(n : ℝ)| hn1 ν hν p.2 hp 2
  change ‖radial ν (frequency n) p.2‖ ≤ _ at hb0
  change ‖radial1 ν (frequency n) p.2‖ ≤ _ at hb1
  change ‖radial2 ν (frequency n) p.2‖ ≤ _ at hb2
  have hfreq : 0 ≤ frequency n := (frequency_pos hn).le
  have hfac : 1 ≤ (1+2*Real.pi)^2*|(n : ℝ)|^2 := by nlinarith [Real.pi_pos,sq_nonneg (|(n : ℝ)|-1)]
  have hfac1 : frequency n ≤ (1+2*Real.pi)^2*|(n : ℝ)|^2 := by
    dsimp [frequency]
    nlinarith [Real.pi_pos,sq_nonneg (|(n : ℝ)|-1),sq_nonneg (2*Real.pi*|(n : ℝ)|)]
  have hfac2 : (frequency n)^2 ≤ (1+2*Real.pi)^2*|(n : ℝ)|^2 := by
    dsimp [frequency]
    nlinarith [Real.pi_pos,sq_nonneg (|(n : ℝ)|),sq_nonneg (2*Real.pi*|(n : ℝ)|)]
  have hmain : ((1+2*Real.pi)^2*|(n : ℝ)|^2)*(C*|(n : ℝ)|^2*Real.exp (-(Real.pi*Y/2)*|(n : ℝ)|)*Real.exp (-Real.pi*p.2/4)) =
      C*(1+2*Real.pi)^2*|(n : ℝ)|^4*Real.exp (-(Real.pi*Y/2)*|(n : ℝ)|)*Real.exp (-Real.pi*p.2/4) := by ring
  rw [← hmain]
  fin_cases j <;> simp only [modeJet,norm_mul,PoincareFourier.norm_phase,one_mul]
  · change ‖radial ν (frequency n) p.2‖ ≤ _
    simpa only [one_mul] using mul_le_mul hfac hb0 (norm_nonneg _) (by positivity)
  · simpa [norm_mul,norm_omega] using mul_le_mul hfac1 hb0 (norm_nonneg _) (by positivity)
  · change ‖radial1 ν (frequency n) p.2‖ ≤ _
    simpa only [one_mul] using mul_le_mul hfac hb1 (norm_nonneg _) (by positivity)
  · simpa [norm_mul,norm_pow,norm_omega] using mul_le_mul hfac2 hb0 (norm_nonneg _) (by positivity)
  · simpa [norm_mul,norm_omega] using mul_le_mul hfac1 hb1 (norm_nonneg _) (by positivity)
  · change ‖radial2 ν (frequency n) p.2‖ ≤ _
    simpa only [one_mul] using mul_le_mul hfac hb2 (norm_nonneg _) (by positivity)

end DirichletWeylBound.EisensteinCuspModes
