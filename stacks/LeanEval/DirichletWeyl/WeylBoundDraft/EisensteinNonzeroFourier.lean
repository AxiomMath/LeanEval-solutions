module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinNonzeroKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinNonzeroFourier

open MeasureTheory Complex NonholomorphicEisenstein EisensteinNonzeroKernel PoincareFourier
open scoped ENNReal NNReal

local instance countableCosets (q : ℕ) : Countable (PoincareSeries.LeftCoset q) :=
  Function.Injective.countable (row_injective q)

/-- Every signed Fourier coefficient of the actual Eisenstein function. -/
def fourierCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ)
    (y : ℝ) (hy : 0 < y) : ℂ :=
  ∫ x : ℝ in 0..1, eisenstein χ s (point x y hy) * phase (-(n : ℝ)*x)

def summandIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ)
    (y : ℝ) (hy : 0 < y) (u : PoincareSeries.LeftCoset q) (x : ℝ) : ℂ :=
  summand χ s u (point x y hy) * phase (-(n : ℝ)*x)

def summandIntegral {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ)
    (y : ℝ) (hy : 0 < y) (u : PoincareSeries.LeftCoset q) : ℂ :=
  ∫ x : ℝ in 0..1, summandIntegrand χ s n y hy u x

theorem norm_summandIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ)
    (y : ℝ) (hy : 0 < y) (u : PoincareSeries.LeftCoset q) (x : ℝ) :
    ‖summandIntegrand χ s n y hy u x‖ = ‖summand χ s u (point x y hy)‖ := by
  simp [summandIntegrand,norm_phase]

theorem continuous_summandIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ)
    (y : ℝ) (hy : 0 < y) (u : PoincareSeries.LeftCoset q) :
    Continuous (summandIntegrand χ s n y hy u) := by
  exact (EisensteinFourier.continuous_summand_line χ s u y hy).mul (by unfold phase; fun_prop)

theorem summable_norm_integrals {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (n : ℤ) (y : ℝ) (hy : 0 < y) :
    Summable (fun u : PoincareSeries.LeftCoset q => ∫ x : ℝ in 0..1, ‖summandIntegrand χ s n y hy u x‖) := by
  simp_rw [norm_summandIntegrand]
  exact EisensteinFourier.summable_norm_integrals χ hs y hy

theorem summable_summandIntegral {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (n : ℤ) (y : ℝ) (hy : 0 < y) : Summable (summandIntegral χ s n y hy) := by
  obtain ⟨M,hM,hb⟩ := EisensteinFourier.interval_majorant χ hs y hy
  apply hM.of_norm_bounded
  intro u
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := summandIntegrand χ s n y hy u) (C := M u) (by
      intro x hx
      rw [norm_summandIntegrand]
      exact hb u x (Set.Ioc_subset_Icc_self (by simpa only [Set.uIoc_of_le zero_le_one] using hx)))
  simpa [summandIntegral] using h

/-- Absolute summability justifies integrating every signed mode term by term. -/
theorem fourierCoefficient_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (n : ℤ) (y : ℝ) (hy : 0 < y) : fourierCoefficient χ s n y hy = ∑' u, summandIntegral χ s n y hy u := by
  have hi (u : PoincareSeries.LeftCoset q) :
      IntegrableOn (summandIntegrand χ s n y hy u) (Set.Ioc (0 : ℝ) 1) :=
    ((continuous_summandIntegrand χ s n y hy u).intervalIntegrable 0 1).1
  have hn : Summable (fun u : PoincareSeries.LeftCoset q =>
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖summandIntegrand χ s n y hy u x‖) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using summable_norm_integrals χ hs n y hy
  have h := integral_tsum_of_summable_integral_norm hi hn
  simpa only [fourierCoefficient,summandIntegral,summandIntegrand,
    intervalIntegral.integral_of_le zero_le_one,tsum_mul_right,eisenstein_eq_tsum] using h.symm

/-- The entire integer-translation orbit unfolds under a proved absolute majorant. -/
theorem periodized_powerFourierKernel_integrals {s : ℂ} (hs : 1/2 < s.re) {C y : ℝ}
    (hC : C ≠ 0) (hy : 0 < y) (n : ℤ) (d : ℝ) :
    HasSum (fun k : ℤ => ∫ x : ℝ in 0..1, powerFourierKernel s C y n (x+d+(k : ℝ)))
      (∫ v : ℝ, powerFourierKernel s C y n v) := by
  have h := (integrable_powerFourierKernel hs hC hy n).hasSum_intervalIntegral d
  refine HasSum.congr_fun h (fun k => ?_)
  simp_rw [add_assoc]
  rw [intervalIntegral.integral_comp_add_right]
  congr 1 <;> ring

theorem row_factor {q C : ℕ} [NeZero C] (χ : DirichletCharacter ℂ q)
    (hqc : q ∣ C) (s : ℂ) (n : ℤ) (d : (ZMod C)ˣ) (k : ℤ) (x y : ℝ) (hy : 0 < y) :
    PoincareSeries.matrixTerm χ 0 (heightPower s) (rowRepresentative hqc d k) (point x y hy) * phase (-(n : ℝ)*x) =
      coefficient χ hqc n 0 d * powerFourierKernel s C y n (x+(KloostermanCosets.lowerRight d : ℝ)/(C : ℝ)+(k : ℝ)) := by
  simpa only [kernel_seed_zero] using rowRepresentative_fourier_factor χ hqc n 0 (heightPower s) d k x y hy

theorem hasSum_row_integrals {q C : ℕ} [NeZero C] (χ : DirichletCharacter ℂ q) (hqc : q ∣ C)
    {s : ℂ} (hs : 1/2 < s.re) (n : ℤ) (d : (ZMod C)ˣ) (y : ℝ) (hy : 0 < y) :
    HasSum (fun k : ℤ => ∫ x : ℝ in 0..1,
      PoincareSeries.matrixTerm χ 0 (heightPower s) (rowRepresentative hqc d k) (point x y hy) * phase (-(n : ℝ)*x))
      (coefficient χ hqc n 0 d * ∫ v : ℝ, powerFourierKernel s C y n v) := by
  have hC : (C : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne C
  have h := (periodized_powerFourierKernel_integrals hs hC hy n ((KloostermanCosets.lowerRight d : ℝ)/(C : ℝ))).mul_left
    (coefficient χ hqc n 0 d)
  refine HasSum.congr_fun h (fun k => ?_)
  simp_rw [row_factor]
  exact intervalIntegral.integral_const_mul _ _

/-- Frozen row arithmetic determines output-first S_chi(n,0;C). -/
theorem fixed_modulus_fourier {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) (n : ℤ) (y : ℝ) (hy : 0 < y) :
    (∑ d : (ZMod (q*r))ˣ, ∑' k : ℤ, ∫ x : ℝ in 0..1,
      PoincareSeries.matrixTerm χ 0 (heightPower s) (rowRepresentative (dvd_mul_right q r) d k) (point x y hy) * phase (-(n : ℝ)*x)) =
      KloostermanPoisson.twistedKloosterman (r := r) χ (n : ZMod (q*r)) 0 *
        ∫ v : ℝ, powerFourierKernel s (q*r) y n v := by
  simp_rw [(hasSum_row_integrals χ (dvd_mul_right q r) hs n _ y hy).tsum_eq]
  rw [← Finset.sum_mul,sum_coefficient χ n 0,Nat.cast_mul]
  simp only [Int.cast_zero]

/-- Exact geometric Fourier expansion for the actual infinite Eisenstein series. -/
theorem fourierCoefficient_geometric {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (n : ℤ) (y : ℝ) (hy : 0 < y) :
    fourierCoefficient χ s n y hy = (if n = 0 then (y : ℂ)^s else 0) +
      ∑' r : ℕ+, KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ
        (n : ZMod (q*(r : ℕ))) 0 * ∫ v : ℝ, powerFourierKernel s ((q*(r : ℕ) : ℕ) : ℝ) y n v := by
  let F := summandIntegral χ s n y hy
  have hF : Summable F := summable_summandIntegral χ hs n y hy
  have hG : Summable (fun u : GeometricIndex q => F (indexCoset u)) :=
    hF.comp_injective (indexCoset_bijective q).injective
  have hP : Summable (fun u : PositiveIndex q => F (positiveCoset u)) :=
    hF.comp_injective positiveCoset_injective
  rw [fourierCoefficient_eq_tsum χ hs n y hy,← (geometricEquiv q).tsum_eq F]
  change (∑' u : GeometricIndex q, F (indexCoset u)) = _
  rw [(hG.comp_injective Sum.inl_injective).tsum_sum (hG.comp_injective Sum.inr_injective)]
  change (∑' _ : Unit, F (PoincareSeries.coset 1)) +
    (∑' u : PositiveIndex q, F (positiveCoset u)) = _
  have hid : F (PoincareSeries.coset 1) = if n = 0 then (y : ℂ)^s else 0 := by
    exact cosetIntegral_identity χ n 0 (heightPower s) y hy
  rw [tsum_fintype,Fintype.sum_unique,hid]
  congr 1
  change (∑' u : (Σ r : ℕ+, (ZMod (q*(r : ℕ)))ˣ × ℤ), F (positiveCoset u)) = _
  rw [hP.tsum_sigma]
  apply tsum_congr
  intro r
  have hr := hP.sigma_factor r
  rw [hr.tsum_prod,tsum_fintype]
  simpa only [F,summandIntegral,summandIntegrand,summand,positiveCoset,positiveRepresentative,PoincareSeries.term_coset,Nat.cast_mul]
    using fixed_modulus_fourier (r := (r : ℕ)) χ (by linarith) n y hy

/-- Existing output-first twisted Kloosterman Dirichlet term; no symmetry is assumed. -/
def modulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ) (r : ℕ+) : ℂ :=
  KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ (n : ZMod (q*(r : ℕ))) 0 /
    (((q*(r : ℕ) : ℕ) : ℂ)^(2*s))

/-- The full nonzero coefficient, derived from the actual Bessel integral. -/
theorem fourierCoefficient_nonzero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) {n : ℤ} (hn : n ≠ 0) (y : ℝ) (hy : 0 < y) :
    fourierCoefficient χ s n y hy =
      (2*(Real.pi : ℂ)^s / Gamma s) * ((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2) *
        (Real.sqrt y : ℂ) * BesselK.K (s-1/2) (2*Real.pi*|(n : ℝ)| * y) *
          ∑' r : ℕ+, modulusTerm χ s n r := by
  rw [fourierCoefficient_geometric χ hs n y hy]
  simp only [hn,↓reduceIte,zero_add]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro r
  have hC : (0 : ℝ) < ((q*(r : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos q) r.pos
  rw [integral_powerFourierKernel (by linarith) hC hy (by exact_mod_cast hn)]
  simp only [modulusTerm,Nat.cast_mul,ofReal_mul,ofReal_natCast]
  ring

theorem norm_twisted_le {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (n : ℤ) :
    ‖KloostermanPoisson.twistedKloosterman (r := r) χ (n : ZMod (q*r)) 0‖ ≤ ((q*r : ℕ) : ℝ) := by
  have he := sum_coefficient (r := r) χ n 0
  simp only [Int.cast_zero] at he
  rw [← he]
  calc
    ‖∑ d : (ZMod (q*r))ˣ, coefficient χ (dvd_mul_right q r) n 0 d‖ ≤
        ∑ d : (ZMod (q*r))ˣ, ‖coefficient χ (dvd_mul_right q r) n 0 d‖ := norm_sum_le _ _
    _ = (Fintype.card (ZMod (q*r))ˣ : ℝ) := by
      simp [coefficient,KloostermanCosets.norm_nebentypus]
    _ ≤ ((q*r : ℕ) : ℝ) := by
      have h := Fintype.card_le_of_injective (fun d : (ZMod (q*r))ˣ => (d : ZMod (q*r))) Units.val_injective
      simpa only [ZMod.card] using (show (Fintype.card (ZMod (q*r))ˣ : ℝ) ≤
        (Fintype.card (ZMod (q*r)) : ℝ) from by exact_mod_cast h)

theorem norm_modulusTerm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (n : ℤ) (r : ℕ+) : ‖modulusTerm χ s n r‖ ≤ ((q*(r : ℕ) : ℕ) : ℝ)^(1-2*s.re) := by
  have hC : (0 : ℝ) < ((q*(r : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos q) r.pos
  have hd : ‖((q*(r : ℕ) : ℕ) : ℂ)^(2*s)‖ = ((q*(r : ℕ) : ℕ) : ℝ)^(2*s.re) := by
    rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hC]
    simp
  rw [modulusTerm,norm_div,hd,Real.rpow_sub hC,Real.rpow_one]
  exact div_le_div_of_nonneg_right (norm_twisted_le (r := (r : ℕ)) χ n) (Real.rpow_nonneg hC.le _)

/-- Absolute convergence is uniform in the signed output mode at the elementary majorant level. -/
theorem summable_norm_modulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (n : ℤ) : Summable (fun r : ℕ+ => ‖modulusTerm χ s n r‖) := by
  have h := ((Real.summable_nat_rpow.mpr (by linarith : 1-2*s.re < -1)).comp_injective
    (show Function.Injective (fun r : ℕ+ => (r : ℕ)) from Subtype.val_injective)).mul_left
      ((q : ℝ)^(1-2*s.re))
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro r
  dsimp only [Function.comp_def]
  rw [← Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg (r : ℕ))]
  simpa only [Nat.cast_mul] using norm_modulusTerm_le χ s n r

theorem summable_modulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (n : ℤ) : Summable (modulusTerm χ s n) :=
  (summable_norm_modulusTerm χ hs n).of_norm

theorem summable_norm_levelModulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (n : ℤ) :
    Summable (fun C : LevelModulus q => ‖modulusTerm χ s n ((levelModulusEquiv q).symm C)‖) := by
  simpa only [Function.comp_def] using
    (summable_norm_modulusTerm χ hs n).comp_injective (levelModulusEquiv q).symm.injective

theorem fourierCoefficient_nonzero_level_moduli {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) {n : ℤ} (hn : n ≠ 0) (y : ℝ) (hy : 0 < y) :
    fourierCoefficient χ s n y hy =
      (2*(Real.pi : ℂ)^s / Gamma s) * ((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2) *
        (Real.sqrt y : ℂ) * BesselK.K (s-1/2) (2*Real.pi*|(n : ℝ)| * y) *
          ∑' C : LevelModulus q, modulusTerm χ s n ((levelModulusEquiv q).symm C) := by
  rw [fourierCoefficient_nonzero χ hs hn y hy,(levelModulusEquiv q).symm.tsum_eq]

/-- The new coefficient agrees exactly with the previously computed zero mode. -/
theorem fourierCoefficient_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (y : ℝ) (hy : 0 < y) :
    fourierCoefficient χ s 0 y hy = EisensteinFourier.constantCoefficient χ s y hy := by
  simp [fourierCoefficient,EisensteinFourier.constantCoefficient,phase]

/-- All Fourier coefficients, with both the constant term and genuine nonzero Bessel modes. -/
theorem fourierCoefficient_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (n : ℤ) (y : ℝ) (hy : 0 < y) :
    fourierCoefficient χ s n y hy =
      if n = 0 then (y : ℂ)^s +
        ((Real.sqrt Real.pi : ℂ) * Gamma (s-1/2) / Gamma s) * (y : ℂ)^(1-s) *
          ∑' r : ℕ+, modulusTerm χ s 0 r
      else (2*(Real.pi : ℂ)^s / Gamma s) * ((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2) *
        (Real.sqrt y : ℂ) * BesselK.K (s-1/2) (2*Real.pi*|(n : ℝ)| * y) *
          ∑' r : ℕ+, modulusTerm χ s n r := by
  by_cases hn : n = 0
  · subst n
    simp only [↓reduceIte]
    rw [fourierCoefficient_zero,EisensteinFourier.constantCoefficient_formula χ hs y hy]
    simp only [modulusTerm,EisensteinFourier.zeroModulusTerm,Int.cast_zero]
  · simp only [hn,↓reduceIte]
    exact fourierCoefficient_nonzero χ hs hn y hy

end DirichletWeylBound.EisensteinNonzeroFourier
