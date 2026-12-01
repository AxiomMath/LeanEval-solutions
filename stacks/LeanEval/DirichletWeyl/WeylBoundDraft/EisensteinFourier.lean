module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinFourier

open MeasureTheory Complex NonholomorphicEisenstein EisensteinKernel PoincareFourier
open scoped ENNReal NNReal

local instance countableCosets (q : ℕ) : Countable (PoincareSeries.LeftCoset q) :=
  Function.Injective.countable (row_injective q)

def constantCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (y : ℝ) (hy : 0 < y) : ℂ :=
  ∫ x : ℝ in 0..1, eisenstein χ s (point x y hy)

def summandIntegral {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (y : ℝ) (hy : 0 < y)
    (u : PoincareSeries.LeftCoset q) : ℂ := ∫ x : ℝ in 0..1, summand χ s u (point x y hy)

theorem continuous_summand_line {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : PoincareSeries.LeftCoset q) (y : ℝ) (hy : 0 < y) :
    Continuous (fun x : ℝ => summand χ s u (point x y hy)) :=
  (continuous_summand χ u).comp (f := fun x : ℝ => (point x y hy,s))
    ((continuous_point y hy).prodMk continuous_const)

/-- One summable majorant applies on the whole closed unit interval. -/
theorem interval_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) : ∃ M : PoincareSeries.LeftCoset q → ℝ, Summable M ∧
      ∀ u x, x ∈ Set.Icc (0 : ℝ) 1 → ‖summand χ s u (point x y hy)‖ ≤ M u := by
  let f : ℝ → UpperHalfPlane × ℂ := fun x => (point x y hy,s)
  have hf : Continuous f := (continuous_point y hy).prodMk continuous_const
  obtain ⟨M,hM,hb⟩ := compact_majorant χ (isCompact_Icc.image hf)
    (show ∀ p ∈ f '' Set.Icc (0 : ℝ) 1, 1 < p.2.re from by
      rintro p ⟨x,_,rfl⟩
      exact hs)
  exact ⟨M,hM,fun u x hx => hb u (f x) ⟨x,hx,rfl⟩⟩

theorem summable_norm_integrals {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) :
    Summable (fun u : PoincareSeries.LeftCoset q => ∫ x : ℝ in 0..1, ‖summand χ s u (point x y hy)‖) := by
  obtain ⟨M,hM,hb⟩ := interval_majorant χ hs y hy
  apply hM.of_norm_bounded
  intro u
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun x => ‖summand χ s u (point x y hy)‖) (C := M u) (by
      intro x hx
      simp only [norm_norm]
      exact hb u x (Set.Ioc_subset_Icc_self (by simpa only [Set.uIoc_of_le zero_le_one] using hx)))
  simpa using h

theorem summable_summandIntegral {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) : Summable (summandIntegral χ s y hy) := by
  obtain ⟨M,hM,hb⟩ := interval_majorant χ hs y hy
  apply hM.of_norm_bounded
  intro u
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun x => summand χ s u (point x y hy)) (C := M u) (by
      intro x hx
      exact hb u x (Set.Ioc_subset_Icc_self (by simpa only [Set.uIoc_of_le zero_le_one] using hx)))
  simpa [summandIntegral] using h

/-- Termwise integration of the actual Eisenstein series, with summable norm integrals. -/
theorem constantCoefficient_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) : constantCoefficient χ s y hy = ∑' u, summandIntegral χ s y hy u := by
  have hi (u : PoincareSeries.LeftCoset q) :
      IntegrableOn (fun x => summand χ s u (point x y hy)) (Set.Ioc (0 : ℝ) 1) :=
    ((continuous_summand_line χ s u y hy).intervalIntegrable 0 1).1
  have hn : Summable (fun u : PoincareSeries.LeftCoset q =>
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖summand χ s u (point x y hy)‖) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using summable_norm_integrals χ hs y hy
  have h := integral_tsum_of_summable_integral_norm hi hn
  simpa only [constantCoefficient,summandIntegral,intervalIntegral.integral_of_le zero_le_one,
    eisenstein_eq_tsum] using h.symm

/-- Periodization of the genuinely integrable Eisenstein height kernel. -/
theorem periodized_powerKernel_integrals {s : ℂ} (hs : 1/2 < s.re) {C y : ℝ}
    (hC : C ≠ 0) (hy : 0 < y) (d : ℝ) :
    HasSum (fun k : ℤ => ∫ x : ℝ in 0..1, powerKernel s C y (x+d+(k : ℝ)))
      (∫ v : ℝ, powerKernel s C y v) := by
  have h := (integrable_powerKernel hs hC hy).hasSum_intervalIntegral d
  have e : (fun k : ℤ => ∫ x : ℝ in 0..1, powerKernel s C y (x+d+(k : ℝ))) =
      fun k : ℤ => ∫ x : ℝ in d + (k : ℝ)..d + (k : ℝ) + 1, powerKernel s C y x := by
    funext k
    simp_rw [add_assoc]
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  rw [e]; exact h

theorem row_factor_zero {q C : ℕ} [NeZero C] (χ : DirichletCharacter ℂ q)
    (hqc : q ∣ C) (s : ℂ) (d : (ZMod C)ˣ) (k : ℤ) (x y : ℝ) (hy : 0 < y) :
    PoincareSeries.matrixTerm χ 0 (heightPower s) (rowRepresentative hqc d k) (point x y hy) =
      coefficient χ hqc 0 0 d * powerKernel s C y (x+(KloostermanCosets.lowerRight d : ℝ)/(C : ℝ)+(k : ℝ)) := by
  simpa [kernel_zero_modes,phase] using rowRepresentative_fourier_factor χ hqc 0 0 (heightPower s) d k x y hy

theorem hasSum_row_integrals {q C : ℕ} [NeZero C] (χ : DirichletCharacter ℂ q) (hqc : q ∣ C)
    {s : ℂ} (hs : 1/2 < s.re) (d : (ZMod C)ˣ) (y : ℝ) (hy : 0 < y) :
    HasSum (fun k : ℤ => ∫ x : ℝ in 0..1,
      PoincareSeries.matrixTerm χ 0 (heightPower s) (rowRepresentative hqc d k) (point x y hy))
      (coefficient χ hqc 0 0 d * ∫ v : ℝ, powerKernel s C y v) := by
  have hC : (C : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne C
  have h := (periodized_powerKernel_integrals hs hC hy ((KloostermanCosets.lowerRight d : ℝ)/(C : ℝ))).mul_left
    (coefficient χ hqc 0 0 d)
  have e : (fun k : ℤ => ∫ x : ℝ in 0..1,
      PoincareSeries.matrixTerm χ 0 (heightPower s) (rowRepresentative hqc d k) (point x y hy)) =
      fun k : ℤ => coefficient χ hqc 0 0 d * ∫ x : ℝ in 0..1, powerKernel s C y
        (x + ((KloostermanCosets.lowerRight d : ℝ)/(C : ℝ)) + (k : ℝ)) := by
    funext k
    simp_rw [row_factor_zero]
    exact intervalIntegral.integral_const_mul _ _
  rw [e]; exact h

theorem fixed_modulus_constant {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) (y : ℝ) (hy : 0 < y) :
    (∑ d : (ZMod (q*r))ˣ, ∑' k : ℤ, ∫ x : ℝ in 0..1,
      PoincareSeries.matrixTerm χ 0 (heightPower s) (rowRepresentative (dvd_mul_right q r) d k) (point x y hy)) =
      KloostermanPoisson.twistedKloosterman (r := r) χ (0 : ZMod (q*r)) 0 *
        ∫ v : ℝ, powerKernel s (q*r) y v := by
  simp_rw [(hasSum_row_integrals χ (dvd_mul_right q r) hs _ y hy).tsum_eq]
  rw [← Finset.sum_mul,sum_coefficient χ 0 0,Nat.cast_mul]
  simp only [Int.cast_zero]

/-- Actual zeroth Fourier coefficient before Gamma evaluation; every infinite swap is justified. -/
theorem constantCoefficient_geometric {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    constantCoefficient χ s y hy = (y : ℂ)^s +
      ∑' r : ℕ+, KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ
        (0 : ZMod (q*(r : ℕ))) 0 * ∫ v : ℝ, powerKernel s ((q*(r : ℕ) : ℕ) : ℝ) y v := by
  let F := summandIntegral χ s y hy
  have hF : Summable F := summable_summandIntegral χ hs y hy
  have hG : Summable (fun u : GeometricIndex q => F (indexCoset u)) :=
    hF.comp_injective (indexCoset_bijective q).injective
  have hP : Summable (fun u : PositiveIndex q => F (positiveCoset u)) :=
    hF.comp_injective positiveCoset_injective
  rw [constantCoefficient_eq_tsum χ hs y hy,← (geometricEquiv q).tsum_eq F]
  change (∑' u : GeometricIndex q, F (indexCoset u)) = _
  rw [(hG.comp_injective Sum.inl_injective).tsum_sum (hG.comp_injective Sum.inr_injective)]
  change (∑' _ : Unit, F (PoincareSeries.coset 1)) +
    (∑' u : PositiveIndex q, F (positiveCoset u)) = _
  have hid : F (PoincareSeries.coset 1) = (y : ℂ)^s := by
    simp [F,summandIntegral,summand_identity,point]
  rw [tsum_fintype,Fintype.sum_unique,hid]
  congr 1
  change (∑' u : (Σ r : ℕ+, (ZMod (q*(r : ℕ)))ˣ × ℤ), F (positiveCoset u)) = _
  rw [hP.tsum_sigma]
  apply tsum_congr
  intro r
  have hr := hP.sigma_factor r
  rw [hr.tsum_prod,tsum_fintype]
  simpa only [F,summandIntegral,summand,positiveCoset,positiveRepresentative,PoincareSeries.term_coset,Nat.cast_mul]
    using fixed_modulus_constant (r := (r : ℕ)) χ (by linarith) y hy

/-- Existing twisted Kloosterman Dirichlet term; no conjugation is added. -/
def zeroModulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (r : ℕ+) : ℂ :=
  KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ (0 : ZMod (q*(r : ℕ))) 0 /
    (((q*(r : ℕ) : ℕ) : ℂ)^(2*s))

/-- Exact constant-term formula of the genuine Eisenstein function on Re(s)>1. -/
theorem constantCoefficient_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    constantCoefficient χ s y hy = (y : ℂ)^s +
      ((Real.sqrt Real.pi : ℂ) * Gamma (s-1/2) / Gamma s) * (y : ℂ)^(1-s) *
        ∑' r : ℕ+, zeroModulusTerm χ s r := by
  rw [constantCoefficient_geometric χ hs y hy,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro r
  have hC : (0 : ℝ) < ((q*(r : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos q) r.pos
  rw [integral_powerKernel (by linarith) hC hy]
  simp only [zeroModulusTerm,Nat.cast_mul,ofReal_mul,ofReal_natCast]
  ring

/-- Elementary absolute bound for the existing zero-frequency twisted Kloosterman sum. -/
theorem norm_twisted_zero_le {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) :
    ‖KloostermanPoisson.twistedKloosterman (r := r) χ (0 : ZMod (q*r)) 0‖ ≤ ((q*r : ℕ) : ℝ) := by
  have he := sum_coefficient (r := r) χ 0 0
  simp only [Int.cast_zero] at he
  rw [← he]
  calc
    ‖∑ d : (ZMod (q*r))ˣ, coefficient χ (dvd_mul_right q r) 0 0 d‖ ≤
        ∑ d : (ZMod (q*r))ˣ, ‖coefficient χ (dvd_mul_right q r) 0 0 d‖ := norm_sum_le _ _
    _ = (Fintype.card (ZMod (q*r))ˣ : ℝ) := by
      simp [coefficient,KloostermanCosets.norm_nebentypus]
    _ ≤ ((q*r : ℕ) : ℝ) := by
      have h := Fintype.card_le_of_injective (fun d : (ZMod (q*r))ˣ => (d : ZMod (q*r))) Units.val_injective
      simpa only [ZMod.card] using (show (Fintype.card (ZMod (q*r))ˣ : ℝ) ≤
        (Fintype.card (ZMod (q*r)) : ℝ) from by exact_mod_cast h)

theorem norm_zeroModulusTerm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (r : ℕ+) : ‖zeroModulusTerm χ s r‖ ≤ ((q*(r : ℕ) : ℕ) : ℝ)^(1-2*s.re) := by
  have hC : (0 : ℝ) < ((q*(r : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos q) r.pos
  have hn : ‖((q*(r : ℕ) : ℕ) : ℂ)^(2*s)‖ = ((q*(r : ℕ) : ℕ) : ℝ)^(2*s.re) := by
    rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hC]
    simp
  rw [zeroModulusTerm,norm_div,hn,Real.rpow_sub hC,Real.rpow_one]
  exact div_le_div_of_nonneg_right (norm_twisted_zero_le (r := (r : ℕ)) χ) (Real.rpow_nonneg hC.le _)

/-- The modulus Dirichlet sum is absolutely convergent for every Re(s)>1. -/
theorem summable_norm_zeroModulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : Summable (fun r : ℕ+ => ‖zeroModulusTerm χ s r‖) := by
  have h := ((Real.summable_nat_rpow.mpr (by linarith : 1-2*s.re < -1)).comp_injective
    (show Function.Injective (fun r : ℕ+ => (r : ℕ)) from Subtype.val_injective)).mul_left
      ((q : ℝ)^(1-2*s.re))
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro r
  dsimp only [Function.comp_def]
  rw [← Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg (r : ℕ))]
  simpa only [Nat.cast_mul] using norm_zeroModulusTerm_le χ s r

theorem summable_zeroModulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : Summable (zeroModulusTerm χ s) :=
  (summable_norm_zeroModulusTerm χ hs).of_norm

/-- Absolute convergence also holds in the literal positive-modulus indexing. -/
theorem summable_norm_levelModulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun C : LevelModulus q => ‖zeroModulusTerm χ s ((levelModulusEquiv q).symm C)‖) := by
  simpa only [Function.comp_def] using
    (summable_norm_zeroModulusTerm χ hs).comp_injective (levelModulusEquiv q).symm.injective

/-- Literal positive-modulus formulation via the already proved c=q*r bijection. -/
theorem constantCoefficient_formula_level_moduli {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    constantCoefficient χ s y hy = (y : ℂ)^s +
      ((Real.sqrt Real.pi : ℂ) * Gamma (s-1/2) / Gamma s) * (y : ℂ)^(1-s) *
        ∑' C : LevelModulus q, zeroModulusTerm χ s ((levelModulusEquiv q).symm C) := by
  rw [constantCoefficient_formula χ hs y hy,(levelModulusEquiv q).symm.tsum_eq]

end DirichletWeylBound.EisensteinFourier
