module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.PoincareFourier

open Complex Matrix Matrix.SpecialLinearGroup CongruenceSubgroup MeasureTheory
open KloostermanCosets
open scoped MatrixGroups Topology ContDiff

/-- The actual point x+iy of the upper half-plane. -/
def point (x y : ℝ) (hy : 0 < y) : UpperHalfPlane := ⟨⟨x,y⟩, hy⟩

theorem point_re (x y : ℝ) (hy : 0 < y) : (point x y hy).re = x := rfl
theorem point_im (x y : ℝ) (hy : 0 < y) : (point x y hy).im = y := rfl

theorem point_coe (x y : ℝ) (hy : 0 < y) :
    (point x y hy : ℂ) = (x : ℂ) + I*y := by
  apply Complex.ext <;> simp [point]

/-- Determinant one yields the genuine affine-minus-reciprocal Mobius formula. -/
theorem mobius_eq_affine (g : SL2) (z : UpperHalfPlane) (hc : g 1 0 ≠ 0) :
    PoincareSeries.mobius g z = (g 0 0 : ℂ)/(g 1 0 : ℂ) -
      1 / ((g 1 0 : ℂ) * ((g 1 0 : ℂ)*(z : ℂ) + (g 1 1 : ℂ))) := by
  have hcC : (g 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hd := PoincareSeries.denominator_ne_zero g z
  change (g 1 0 : ℂ)*(z : ℂ) + (g 1 1 : ℂ) ≠ 0 at hd
  have hdet : (g 0 0 : ℂ)*(g 1 1 : ℂ) - (g 0 1 : ℂ)*(g 1 0 : ℂ) = 1 := by
    exact_mod_cast determinant_entries g
  have hd' : (z : ℂ)*(g 1 0 : ℂ)+(g 1 1 : ℂ) ≠ 0 := by simpa only [mul_comm] using hd
  unfold PoincareSeries.mobius
  field_simp [hcC, hd, hd']
  linear_combination -hdet

/-- The shifted denominator uses the variable v=x+d/c; its Jacobian is one. -/
theorem denominator_shift (g : SL2) (z : UpperHalfPlane) (hc : g 1 0 ≠ 0) :
    PoincareSeries.denominator g z =
      (g 1 0 : ℂ)*((z : ℂ)+(g 1 1 : ℂ)/(g 1 0 : ℂ)) := by
  have hcC : (g 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  unfold PoincareSeries.denominator
  field_simp

theorem shifted_point_ne_zero (g : SL2) (z : UpperHalfPlane) (hc : g 1 0 ≠ 0) :
    (z : ℂ)+(g 1 1 : ℂ)/(g 1 0 : ℂ) ≠ 0 := by
  intro h
  have hd := PoincareSeries.denominator_ne_zero g z
  rw [denominator_shift g z hc, h, mul_zero] at hd
  exact hd rfl

theorem mobius_eq_shifted (g : SL2) (z : UpperHalfPlane) (hc : g 1 0 ≠ 0) :
    PoincareSeries.mobius g z = (g 0 0 : ℂ)/(g 1 0 : ℂ) -
      1 / ((g 1 0 : ℂ)^2 * ((z : ℂ)+(g 1 1 : ℂ)/(g 1 0 : ℂ))) := by
  rw [mobius_eq_affine g z hc]
  congr 2
  have hs := denominator_shift g z hc
  change (g 1 0 : ℂ)*(z : ℂ)+(g 1 1 : ℂ) = _ at hs
  rw [hs]
  ring

theorem normSq_shifted (g : SL2) (x y : ℝ) (hy : 0 < y) :
    Complex.normSq ((point x y hy : ℂ)+(g 1 1 : ℂ)/(g 1 0 : ℂ)) =
      (x+(g 1 1 : ℝ)/(g 1 0 : ℝ))^2+y^2 := by
  rw [← Complex.ofReal_intCast (g 1 1), ← Complex.ofReal_intCast (g 1 0),
    ← Complex.ofReal_div]
  simp [Complex.normSq, point, pow_two]

theorem re_smul (g : SL2) (x y : ℝ) (hy : 0 < y) (hc : g 1 0 ≠ 0) :
    (g • point x y hy).re = (g 0 0 : ℝ)/(g 1 0 : ℝ) -
      (x+(g 1 1 : ℝ)/(g 1 0 : ℝ)) /
        ((g 1 0 : ℝ)^2*((x+(g 1 1 : ℝ)/(g 1 0 : ℝ))^2+y^2)) := by
  have he : ((g • point x y hy : UpperHalfPlane) : ℂ) =
      PoincareSeries.mobius g (point x y hy) := by
    simpa [PoincareSeries.mobius] using UpperHalfPlane.coe_specialLinearGroup_apply g (point x y hy)
  change (((g • point x y hy : UpperHalfPlane) : ℂ)).re = _
  rw [he, mobius_eq_shifted g _ hc]
  rw [one_div, _root_.mul_inv_rev]
  rw [← Complex.ofReal_intCast (g 0 0), ← Complex.ofReal_intCast (g 1 0),
    ← Complex.ofReal_intCast (g 1 1), ← Complex.ofReal_div, ← Complex.ofReal_div,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.inv_re, Complex.add_re]
  have hn : Complex.normSq ((point x y hy : ℂ)+(((g 1 1 : ℝ)/(g 1 0 : ℝ) : ℝ) : ℂ)) =
      (x+(g 1 1 : ℝ)/(g 1 0 : ℝ))^2+y^2 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_intCast] using normSq_shifted g x y hy
  rw [hn]
  change _ - (x+(g 1 1 : ℝ)/(g 1 0 : ℝ))/
    ((x+(g 1 1 : ℝ)/(g 1 0 : ℝ))^2+y^2) * ((g 1 0 : ℝ)^2)⁻¹ = _
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- The true imaginary coordinate in the same shift variable. -/
theorem im_smul (g : SL2) (x y : ℝ) (hy : 0 < y) (hc : g 1 0 ≠ 0) :
    (g • point x y hy).im = y /
      ((g 1 0 : ℝ)^2*((x+(g 1 1 : ℝ)/(g 1 0 : ℝ))^2+y^2)) := by
  rw [PoincareSeries.im_smul, denominator_shift g _ hc, map_mul, normSq_shifted]
  have hn : Complex.normSq (g 1 0 : ℂ) = (g 1 0 : ℝ)^2 := by
    simp [Complex.normSq, pow_two]
  rw [hn, point_im]

/-- The unit-period additive phase with literal 2*pi normalization. -/
def phase (v : ℝ) : ℂ := Complex.exp (2*Real.pi*I*(v : ℂ))

theorem phase_add (v w : ℝ) : phase (v+w) = phase v * phase w := by
  simp [phase, mul_add, Complex.exp_add]

theorem phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  rw [phase, Complex.ofReal_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem norm_phase (v : ℝ) : ‖phase v‖ = 1 := by
  simp [phase, Complex.norm_exp]

/-- The real-line geometric Fourier kernel in the v=x+d/c convention. -/
def kernel (m n : ℤ) (φ : ℝ → ℂ) (c y v : ℝ) : ℂ :=
  phase (-(m : ℝ)*v - (n : ℝ)*v/(c^2*(v^2+y^2))) * φ (y/(c^2*(v^2+y^2)))

/-- The arithmetic phase has bottom-right-first parameters (m,n). -/
def matrixPhase (m n : ℤ) (g : SL2) : ℂ :=
  phase (((m : ℝ)*(g 1 1 : ℝ)+(n : ℝ)*(g 0 0 : ℝ))/(g 1 0 : ℝ))

theorem seed_eq_phase (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    PoincareSeries.seed n φ z = phase ((n : ℝ)*z.re) * φ z.im := by
  unfold PoincareSeries.seed phase
  congr 2
  push_cast
  ring

theorem matrixTerm_fourier_factor {q : ℕ} (χ : DirichletCharacter ℂ q)
    (m n : ℤ) (φ : ℝ → ℂ) (g : Gamma0 q) (x y : ℝ) (hy : 0 < y)
    (hc : g.val 1 0 ≠ 0) :
    PoincareSeries.matrixTerm χ n φ g (point x y hy) * phase (-(m : ℝ)*x) =
      (nebentypus χ g)⁻¹ * matrixPhase m n g.val *
        kernel m n φ (g.val 1 0) y (x+(g.val 1 1 : ℝ)/(g.val 1 0 : ℝ)) := by
  rw [PoincareSeries.matrixTerm, seed_eq_phase, re_smul _ _ _ hy hc, im_smul _ _ _ hy hc]
  let v := x+(g.val 1 1 : ℝ)/(g.val 1 0 : ℝ)
  let D := (g.val 1 0 : ℝ)^2*(v^2+y^2)
  have hp : phase ((n : ℝ)*((g.val 0 0 : ℝ)/(g.val 1 0 : ℝ)-v/D)) * phase (-(m : ℝ)*x) =
      matrixPhase m n g.val * phase (-(m : ℝ)*v-(n : ℝ)*v/D) := by
    rw [← phase_add, matrixPhase, ← phase_add]
    congr 1
    dsimp [v, D]
    ring
  unfold kernel
  change _ * (phase ((n : ℝ)*((g.val 0 0 : ℝ)/(g.val 1 0 : ℝ)-v/D))*φ (y/D)) *
      phase (-(m : ℝ)*x) = _ * matrixPhase m n g.val * (phase (-(m : ℝ)*v-(n : ℝ)*v/D)*φ (y/D))
  linear_combination (nebentypus χ g)⁻¹ * φ (y/D) * hp

/-- Representatives with bottom row (c,d.val+c*k), with no quotient of d by c. -/
def rowRepresentative {q c : ℕ} [NeZero c] (hqc : q ∣ c) (d : (ZMod c)ˣ) (k : ℤ) : Gamma0 q :=
  cellGamma0 hqc (translated 0 k (cellRepresentative d))

theorem rowRepresentative_upperLeft {q c : ℕ} [NeZero c] (hqc : q ∣ c) (d : (ZMod c)ˣ) (k : ℤ) :
    (rowRepresentative hqc d k).val 0 0 = upperLeft d := by
  change (translated 0 k (cellRepresentative d)).val 0 0 = _
  rw [translated_upperLeft]
  simp [cellRepresentative, representativeSL]

theorem rowRepresentative_lowerLeft {q c : ℕ} [NeZero c] (hqc : q ∣ c) (d : (ZMod c)ˣ) (k : ℤ) :
    (rowRepresentative hqc d k).val 1 0 = (c : ℤ) :=
  (translated 0 k (cellRepresentative d)).property

theorem rowRepresentative_lowerRight {q c : ℕ} [NeZero c] (hqc : q ∣ c) (d : (ZMod c)ˣ) (k : ℤ) :
    (rowRepresentative hqc d k).val 1 1 = (c : ℤ)*k+lowerRight d := by
  change (translated 0 k (cellRepresentative d)).val 1 1 = _
  rw [translated_lowerRight]
  rfl

theorem rowRepresentative_weight {q c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ q)
    (hqc : q ∣ c) (d : (ZMod c)ˣ) (k : ℤ) :
    nebentypus χ (rowRepresentative hqc d k) =
      nebentypus χ (cellGamma0 hqc (cellRepresentative d)) :=
  nebentypus_translated χ hqc 0 k (cellRepresentative d)

theorem phase_int_div (l : ℤ) (c : ℕ) [NeZero c] :
    phase ((l : ℝ)/(c : ℝ)) = ZMod.stdAddChar (l : ZMod c) := by
  rw [phase, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

/-- Exact finite arithmetic phase in every translated representative. -/
theorem rowRepresentative_phase {q c : ℕ} [NeZero c] (hqc : q ∣ c)
    (m n : ℤ) (d : (ZMod c)ˣ) (k : ℤ) :
    matrixPhase m n (rowRepresentative hqc d k).val =
      ZMod.stdAddChar ((m : ZMod c)*(d : ZMod c)+(n : ZMod c)*(↑(d⁻¹) : ZMod c)) := by
  rw [matrixPhase, rowRepresentative_lowerRight, rowRepresentative_lowerLeft, rowRepresentative_upperLeft]
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have he : ((m : ℝ)*((c : ℝ)*(k : ℝ)+(lowerRight d : ℝ))+(n : ℝ)*(upperLeft d : ℝ))/(c : ℝ) =
      ((m*k : ℤ) : ℝ) + (((m*lowerRight d+n*upperLeft d : ℤ) : ℝ)/(c : ℝ)) := by
    push_cast
    field_simp
    ring
  push_cast
  rw [he, phase_add, phase_int, one_mul, phase_int_div]
  congr 1
  push_cast
  rw [lowerRight_cast, upperLeft_cast]

/-- The finite arithmetic coefficients are the actual existing twisted Kloosterman sum. -/
theorem sum_rowRepresentative_coefficients {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m n : ℤ) (k : ℤ) :
    (∑ d : (ZMod (q*r))ˣ,
      (nebentypus χ (rowRepresentative (dvd_mul_right q r) d k))⁻¹ *
        matrixPhase m n (rowRepresentative (dvd_mul_right q r) d k).val) =
      KloostermanPoisson.twistedKloosterman χ (m : ZMod (q*r)) (n : ZMod (q*r)) := by
  unfold KloostermanPoisson.twistedKloosterman
  apply Finset.sum_congr rfl
  intro d _
  rw [rowRepresentative_weight, representative_weight, rowRepresentative_phase]

/-- Denominators in the real-line kernel are strictly positive. -/
theorem kernel_denominator_pos {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) (v : ℝ) :
    0 < c^2*(v^2+y^2) := mul_pos (sq_pos_of_ne_zero hc) (by nlinarith [sq_nonneg v])

theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

theorem continuous_kernel (m n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) : Continuous (kernel m n φ c y) := by
  have hd : Continuous (fun v : ℝ => c^2*(v^2+y^2)) := by fun_prop
  have hn : ∀ v : ℝ, c^2*(v^2+y^2) ≠ 0 := fun v => (kernel_denominator_pos hc hy v).ne'
  unfold kernel
  exact (continuous_phase.comp
    ((continuous_const.mul continuous_id).sub
      ((continuous_const.mul continuous_id).div hd hn))).mul
        (hφ.comp (continuous_const.div hd hn))

theorem kernel_support_denominator_bound (m n : ℤ) (φ : ℝ → ℂ) {a c y v : ℝ}
    (_ha : 0 < a) (hs : ∀ t < a, φ t = 0) (hc : c ≠ 0) (hy : 0 < y)
    (hv : kernel m n φ c y v ≠ 0) : a*(c^2*(v^2+y^2)) ≤ y := by
  have hφ : φ (y/(c^2*(v^2+y^2))) ≠ 0 := by
    intro h
    exact hv (by rw [kernel, h, mul_zero])
  have hH : a ≤ y/(c^2*(v^2+y^2)) := by
    by_contra h
    exact hφ (hs _ (lt_of_not_ge h))
  exact (le_div_iff₀ (kernel_denominator_pos hc hy v)).mp hH

theorem kernel_support_square_bound (m n : ℤ) (φ : ℝ → ℂ) {a c y v : ℝ}
    (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (hc : c ≠ 0) (hy : 0 < y)
    (hv : kernel m n φ c y v ≠ 0) : v^2 ≤ y/(a*c^2) := by
  have hd := kernel_support_denominator_bound m n φ ha hs hc hy hv
  apply (le_div_iff₀ (mul_pos ha (sq_pos_of_ne_zero hc))).mpr
  nlinarith [mul_nonneg (mul_pos ha (sq_pos_of_ne_zero hc)).le (sq_nonneg y)]

/-- Only c with c^2*y <= 1/a can contribute. -/
theorem kernel_support_modulus_bound (m n : ℤ) (φ : ℝ → ℂ) {a c y v : ℝ}
    (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (hc : c ≠ 0) (hy : 0 < y)
    (hv : kernel m n φ c y v ≠ 0) : c^2*y ≤ 1/a := by
  have hd := kernel_support_denominator_bound m n φ ha hs hc hy hv
  apply (le_div_iff₀ ha).mpr
  apply le_of_mul_le_mul_right (a := y) ?_ hy
  nlinarith [mul_nonneg (mul_pos ha (sq_pos_of_ne_zero hc)).le (sq_nonneg v)]

theorem hasCompactSupport_kernel (m n : ℤ) (φ : ℝ → ℂ) {a c y : ℝ}
    (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (hc : c ≠ 0) (hy : 0 < y) :
    HasCompactSupport (kernel m n φ c y) := by
  let B := y/(a*c^2)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Set.Icc (-(B+1)) (B+1)))
  intro v hv
  have hb := kernel_support_square_bound m n φ ha hs hc hy hv
  have hB : 0 ≤ B := div_nonneg hy.le (mul_nonneg ha.le (sq_nonneg c))
  have hvB : |v| ≤ B+1 := by
    change v^2 ≤ B at hb
    nlinarith [sq_nonneg (|v|-1), sq_abs v]
  exact abs_le.mp hvB

theorem integrable_kernel (m n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a c y : ℝ}
    (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (hc : c ≠ 0) (hy : 0 < y) :
    Integrable (kernel m n φ c y) :=
  (continuous_kernel m n φ hφ hc hy).integrable_of_hasCompactSupport
    (hasCompactSupport_kernel m n φ ha hs hc hy)

/-- Exact interval periodization, with unit Jacobian and arbitrary real residue shift. -/
theorem periodized_kernel_integrals (m n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a c y : ℝ} (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (hc : c ≠ 0) (hy : 0 < y) (d : ℝ) :
    HasSum (fun k : ℤ => ∫ x : ℝ in 0..1, kernel m n φ c y (x+d+(k : ℝ)))
      (∫ v : ℝ, kernel m n φ c y v) := by
  have h := (integrable_kernel m n φ hφ ha hs hc hy).hasSum_intervalIntegral d
  convert h using 1
  all_goals try rfl
  funext k
  simp_rw [add_assoc]
  rw [intervalIntegral.integral_comp_add_right]
  congr 1 <;> ring

/-- Arithmetic coefficient at a fixed primitive residue, with the verified phase orientation. -/
def coefficient {q c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ q) (hqc : q ∣ c)
    (m n : ℤ) (d : (ZMod c)ˣ) : ℂ :=
  (nebentypus χ (cellGamma0 hqc (cellRepresentative d)))⁻¹ *
    ZMod.stdAddChar ((m : ZMod c)*(d : ZMod c)+(n : ZMod c)*(↑(d⁻¹) : ZMod c))

theorem sum_coefficient {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m n : ℤ) :
    (∑ d : (ZMod (q*r))ˣ, coefficient χ (dvd_mul_right q r) m n d) =
      KloostermanPoisson.twistedKloosterman χ (m : ZMod (q*r)) (n : ZMod (q*r)) := by
  have h := sum_rowRepresentative_coefficients (r := r) χ m n 0
  simpa only [rowRepresentative_weight, rowRepresentative_phase, coefficient] using h

/-- Exact translated summand: the shift v=x+d/c+k has no scale Jacobian. -/
theorem rowRepresentative_fourier_factor {q c : ℕ} [NeZero c]
    (χ : DirichletCharacter ℂ q) (hqc : q ∣ c) (m n : ℤ) (φ : ℝ → ℂ)
    (d : (ZMod c)ˣ) (k : ℤ) (x y : ℝ) (hy : 0 < y) :
    PoincareSeries.matrixTerm χ n φ (rowRepresentative hqc d k) (point x y hy) * phase (-(m : ℝ)*x) =
      coefficient χ hqc m n d * kernel m n φ c y (x+(lowerRight d : ℝ)/(c : ℝ)+(k : ℝ)) := by
  have hcZ : (c : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  rw [matrixTerm_fourier_factor χ m n φ _ x y hy (by rwa [rowRepresentative_lowerLeft]),
    rowRepresentative_weight, rowRepresentative_phase, rowRepresentative_lowerLeft,
    rowRepresentative_lowerRight]
  have he : x+(((c : ℤ)*k+lowerRight d : ℤ) : ℝ)/((c : ℤ) : ℝ) =
      x+(lowerRight d : ℝ)/(c : ℝ)+(k : ℝ) := by
    push_cast
    field_simp
    ring
  rw [he, Int.cast_natCast]
  rfl

/-- The complete translate orbit unfolds to the real-line kernel integral. -/
theorem hasSum_rowRepresentative_fourier_integrals {q c : ℕ} [NeZero c]
    (χ : DirichletCharacter ℂ q) (hqc : q ∣ c) (m n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a : ℝ} (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (d : (ZMod c)ˣ) (y : ℝ) (hy : 0 < y) :
    HasSum (fun k : ℤ => ∫ x : ℝ in 0..1,
      PoincareSeries.matrixTerm χ n φ (rowRepresentative hqc d k) (point x y hy) * phase (-(m : ℝ)*x))
      (coefficient χ hqc m n d * ∫ v : ℝ, kernel m n φ c y v) := by
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have h := (periodized_kernel_integrals m n φ hφ ha hs hc hy ((lowerRight d : ℝ)/(c : ℝ))).mul_left
    (coefficient χ hqc m n d)
  convert h using 1
  all_goals try rfl
  funext k
  simp_rw [rowRepresentative_fourier_factor]
  exact intervalIntegral.integral_const_mul _ _

/-- The genuine fixed-modulus geometric Fourier coefficient contains exactly S_chi(m,n;c). -/
theorem fixed_modulus_fourier_integrals {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a : ℝ} (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (y : ℝ) (hy : 0 < y) :
    (∑ d : (ZMod (q*r))ˣ, ∑' k : ℤ, ∫ x : ℝ in 0..1,
      PoincareSeries.matrixTerm χ n φ (rowRepresentative (dvd_mul_right q r) d k) (point x y hy) *
        phase (-(m : ℝ)*x)) =
      KloostermanPoisson.twistedKloosterman χ (m : ZMod (q*r)) (n : ZMod (q*r)) *
        ∫ v : ℝ, kernel m n φ (q*r) y v := by
  simp_rw [(hasSum_rowRepresentative_fourier_integrals χ (dvd_mul_right q r) m n φ hφ ha hs _ y hy).tsum_eq]
  rw [← Finset.sum_mul, sum_coefficient, Nat.cast_mul]

/-- The complete nonidentity geometric index: c=q*r>0, primitive residue, and every translate. -/
def PositiveIndex (q : ℕ) := Σ r : ℕ+, (ZMod (q*(r : ℕ)))ˣ × ℤ

def positiveRepresentative {q : ℕ} [NeZero q] (u : PositiveIndex q) : Gamma0 q :=
  rowRepresentative (dvd_mul_right q (u.1 : ℕ)) u.2.1 u.2.2

def positiveCoset {q : ℕ} [NeZero q] (u : PositiveIndex q) : PoincareSeries.LeftCoset q :=
  PoincareSeries.coset (positiveRepresentative u)

theorem positiveRepresentative_canonical {q : ℕ} [NeZero q] (u : PositiveIndex q) :
    PoincareSeries.Canonical ((positiveRepresentative u).val.val 1) := by
  left
  change 0 < (rowRepresentative (dvd_mul_right q (u.1 : ℕ)) u.2.1 u.2.2).val 1 0
  rw [rowRepresentative_lowerLeft]
  exact_mod_cast Nat.mul_pos (NeZero.pos q) u.1.pos

theorem positiveCoset_ne_identity {q : ℕ} [NeZero q] (u : PositiveIndex q) :
    positiveCoset u ≠ PoincareSeries.coset (1 : Gamma0 q) := by
  intro h
  have hr := (PoincareSeries.coset_eq_iff_of_canonical (positiveRepresentative u) 1
    (positiveRepresentative_canonical u) (Or.inr ⟨rfl,rfl⟩)).mp h
  have hc := congrFun hr 0
  change 0 = (positiveRepresentative u).val 1 0 at hc
  have hp : 0 < (positiveRepresentative u).val 1 0 := by
    change 0 < (rowRepresentative (dvd_mul_right q (u.1 : ℕ)) u.2.1 u.2.2).val 1 0
    rw [rowRepresentative_lowerLeft]
    exact_mod_cast Nat.mul_pos (NeZero.pos q) u.1.pos
  omega

theorem positiveCoset_injective {q : ℕ} [NeZero q] : Function.Injective (@positiveCoset q _) := by
  rintro ⟨r,d,k⟩ ⟨s,e,l⟩ h
  have hr := (PoincareSeries.coset_eq_iff_of_canonical _ _
    (positiveRepresentative_canonical ⟨r,d,k⟩) (positiveRepresentative_canonical ⟨s,e,l⟩)).mp h
  have hc := congrFun hr 0
  change (rowRepresentative (dvd_mul_right q (s : ℕ)) e l).val 1 0 =
    (rowRepresentative (dvd_mul_right q (r : ℕ)) d k).val 1 0 at hc
  rw [rowRepresentative_lowerLeft, rowRepresentative_lowerLeft] at hc
  have hrs : r = s := by
    apply Subtype.ext
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos q)
    exact_mod_cast hc.symm
  subst s
  have hd := congrFun hr 1
  change (rowRepresentative (dvd_mul_right q (r : ℕ)) e l).val 1 1 =
    (rowRepresentative (dvd_mul_right q (r : ℕ)) d k).val 1 1 at hd
  rw [rowRepresentative_lowerRight, rowRepresentative_lowerRight] at hd
  have hde : e = d := by
    apply Units.ext
    have heq := congrArg (fun z : ℤ => (z : ZMod (q*(r : ℕ)))) hd
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_add, lowerRight_cast] using heq
  subst e
  have hk : l = k := by
    have hc0 : (q*(r : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_ne_zero (NeZero.ne q) r.ne_zero)
    exact mul_left_cancel₀ hc0 (add_right_cancel hd)
  subst l
  rfl

/-- Same lower-left entry and residue label give exactly an integer right translate modulo the left stabilizer. -/
theorem coset_eq_rowRepresentative {q c : ℕ} [NeZero c] (hqc : q ∣ c) (g : Cell c) :
    ∃ k : ℤ, PoincareSeries.coset (cellGamma0 hqc g) =
      PoincareSeries.coset (rowRepresentative hqc (label g) k) := by
  obtain ⟨l,k,hg⟩ := representative_class g
  refine ⟨k, ?_⟩
  apply (PoincareSeries.coset_eq_iff _ _).mpr
  left
  ext j
  fin_cases j
  · exact (translated 0 k (cellRepresentative (label g))).property.trans g.property.symm
  · change (translated 0 k (cellRepresentative (label g))).val 1 1 = g.val 1 1
    rw [translated_lowerRight]
    have hd := congrArg (fun u : Cell c => u.val 1 1) hg
    rw [translated_lowerRight] at hd
    exact hd

/-- Every nonidentity left coset occurs in the complete positive index. -/
theorem exists_positiveCoset_or_identity {q : ℕ} [NeZero q] (x : PoincareSeries.LeftCoset q) :
    x = PoincareSeries.coset (1 : Gamma0 q) ∨ ∃ u : PositiveIndex q, positiveCoset u = x := by
  obtain ⟨g, hg, hcanon⟩ := PoincareSeries.exists_canonical_representative x
  rcases hcanon with hc | ⟨hc,hd⟩
  · right
    let c := (g.val 1 0).toNat
    have hcast : (c : ℤ) = g.val 1 0 := Int.toNat_of_nonneg hc.le
    have hcpos : 0 < c := by exact_mod_cast (hcast.symm ▸ hc)
    have hqc : q ∣ c := by
      have hdiv := PoincareSeries.bottom_row_level g
      rw [← hcast] at hdiv
      exact_mod_cast hdiv
    obtain ⟨r, hr⟩ := hqc
    have hrpos : 0 < r := by
      rw [hr] at hcpos
      exact Nat.pos_of_mul_pos_left hcpos
    let : NeZero r := ⟨Nat.ne_of_gt hrpos⟩
    let rr : ℕ+ := ⟨r, hrpos⟩
    let cell : Cell (q*r) := ⟨g.val, by rw [← hr]; exact hcast.symm⟩
    obtain ⟨k,hk⟩ := coset_eq_rowRepresentative (dvd_mul_right q r) cell
    refine ⟨⟨rr,label cell,k⟩, ?_⟩
    exact hk.symm.trans hg
  · left
    rw [← hg]
    apply (PoincareSeries.coset_eq_iff _ _).mpr
    left
    ext j
    fin_cases j <;> simp [hc,hd]

/-- Identity cusp plus the genuine primitive-row translates, without omissions or multiplicity. -/
abbrev GeometricIndex (q : ℕ) := Unit ⊕ PositiveIndex q

def indexRepresentative {q : ℕ} [NeZero q] : GeometricIndex q → Gamma0 q
  | .inl _ => 1
  | .inr u => positiveRepresentative u

def indexCoset {q : ℕ} [NeZero q] (u : GeometricIndex q) : PoincareSeries.LeftCoset q :=
  PoincareSeries.coset (indexRepresentative u)

theorem indexCoset_bijective (q : ℕ) [NeZero q] : Function.Bijective (@indexCoset q _) := by
  constructor
  · intro u v h
    cases u with
    | inl u =>
      cases v with
      | inl v => rfl
      | inr v => exact (positiveCoset_ne_identity v h.symm).elim
    | inr u =>
      cases v with
      | inl v => exact (positiveCoset_ne_identity u h).elim
      | inr v => exact congrArg Sum.inr (positiveCoset_injective h)
  · intro x
    rcases exists_positiveCoset_or_identity x with h | ⟨u,hu⟩
    · exact ⟨.inl (), h.symm⟩
    · exact ⟨.inr u, hu⟩

def geometricEquiv (q : ℕ) [NeZero q] : GeometricIndex q ≃ PoincareSeries.LeftCoset q :=
  Equiv.ofBijective indexCoset (indexCoset_bijective q)

theorem continuous_point (y : ℝ) (hy : 0 < y) : Continuous (fun x => point x y hy) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ℝ => (point x y hy : ℂ))
  simp_rw [point_coe]
  fun_prop

/-- The actual Fourier coefficient integrand, indexed by genuine left cosets. -/
def cosetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℤ) (φ : ℝ → ℂ)
    (y : ℝ) (hy : 0 < y) (u : PoincareSeries.LeftCoset q) (x : ℝ) : ℂ :=
  PoincareSeries.term χ n φ u (point x y hy) * phase (-(m : ℝ)*x)

def cosetIntegral {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℤ) (φ : ℝ → ℂ)
    (y : ℝ) (hy : 0 < y) (u : PoincareSeries.LeftCoset q) : ℂ :=
  ∫ x : ℝ in 0..1, cosetIntegrand χ m n φ y hy u x

/-- The actual Fourier coefficient on the horizontal unit interval. -/
def fourierCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℤ) (φ : ℝ → ℂ)
    (y : ℝ) (hy : 0 < y) : ℂ :=
  ∫ x : ℝ in 0..1, PoincareSeries.series χ n φ (point x y hy) * phase (-(m : ℝ)*x)

theorem continuous_cosetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) (y : ℝ) (hy : 0 < y) (u : PoincareSeries.LeftCoset q) :
    Continuous (cosetIntegrand χ m n φ y hy u) :=
  ((PoincareSeries.continuous_term χ n φ hφ u).comp (continuous_point y hy)).mul
    (continuous_phase.comp (continuous_const.mul continuous_id))

theorem finite_cosetIntegrand_support {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (y : ℝ) (hy : 0 < y) :
    Set.Finite {u : PoincareSeries.LeftCoset q |
      (Function.support (cosetIntegrand χ m n φ y hy u) ∩ Set.Icc 0 1).Nonempty} := by
  have hf := PoincareSeries.finite_support_on_compact χ n φ ha hs
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).image (continuous_point y hy))
  apply hf.subset
  rintro u ⟨x, hx, hxI⟩
  refine ⟨point x y hy, ?_, x, hxI, rfl⟩
  intro h
  exact hx (by rw [cosetIntegrand, h, zero_mul])

/-- A coset missing the compact horizontal segment has zero integral. -/
theorem cosetIntegral_eq_zero_of_no_support {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) (y : ℝ) (hy : 0 < y) (u : PoincareSeries.LeftCoset q)
    (h : ¬(Function.support (cosetIntegrand χ m n φ y hy u) ∩ Set.Icc 0 1).Nonempty) :
    cosetIntegral χ m n φ y hy u = 0 := by
  unfold cosetIntegral
  calc
    _ = ∫ x : ℝ in 0..1, (0 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      by_contra hn
      exact h ⟨x, hn, by simpa only [Set.uIcc_of_le zero_le_one] using hx⟩
    _ = 0 := by simp

theorem finite_cosetIntegral_support {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (y : ℝ) (hy : 0 < y) :
    Set.Finite (Function.support (cosetIntegral χ m n φ y hy)) := by
  apply (finite_cosetIntegrand_support χ m n φ ha hs y hy).subset
  intro u hu
  by_contra h
  exact hu (cosetIntegral_eq_zero_of_no_support χ m n φ y hy u h)

/-- Every interchange here is a finite sum uniformly on the integration interval. -/
theorem fourierCoefficient_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a : ℝ} (ha : 0 < a) (hs : ∀ t < a, φ t = 0)
    (y : ℝ) (hy : 0 < y) :
    fourierCoefficient χ m n φ y hy = ∑' u, cosetIntegral χ m n φ y hy u := by
  classical
  let hf := finite_cosetIntegrand_support χ m n φ ha hs y hy
  let S := hf.toFinset
  have hz : ∀ u ∉ S, ∀ x ∈ Set.Icc (0 : ℝ) 1, cosetIntegrand χ m n φ y hy u x = 0 := by
    intro u hu x hx
    by_contra hn
    exact hu (hf.mem_toFinset.mpr ⟨x,hn,hx⟩)
  have hi : ∀ u ∉ S, cosetIntegral χ m n φ y hy u = 0 := by
    intro u hu
    apply cosetIntegral_eq_zero_of_no_support
    rintro ⟨x,hx,hxI⟩
    exact hx (hz u hu x hxI)
  rw [tsum_eq_sum hi]
  unfold fourierCoefficient
  calc
    _ = ∫ x : ℝ in 0..1, ∑ u ∈ S, cosetIntegrand χ m n φ y hy u x := by
      apply intervalIntegral.integral_congr
      intro x hx
      change (∑' u, PoincareSeries.term χ n φ u (point x y hy)) * phase (-(m : ℝ)*x) = _
      rw [← tsum_mul_right]
      apply tsum_eq_sum
      intro u hu
      exact hz u hu x (by simpa only [Set.uIcc_of_le zero_le_one] using hx)
    _ = _ := intervalIntegral.integral_finsetSum (fun u _ =>
      (continuous_cosetIntegrand χ m n φ hφ y hy u).intervalIntegrable 0 1)

/-- Orthogonality of every signed integral Fourier mode, including zero. -/
theorem integral_phase_int (k : ℤ) :
    (∫ x : ℝ in 0..1, phase ((k : ℝ)*x)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, phase]
  simp only [hk, ↓reduceIte]
  have hc : 2*(Real.pi : ℂ)*I*(k : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) I_ne_zero) ?_
    · exact_mod_cast Real.pi_ne_zero
    · exact_mod_cast hk
  have h := integral_exp_mul_complex (a := 0) (b := 1) hc
  have he : Complex.exp (2*(Real.pi : ℂ)*I*(k : ℂ)) = 1 := by
    simpa only [phase, Complex.ofReal_intCast] using phase_int k
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_one, mul_zero, Complex.exp_zero,
    he, sub_self, zero_div] at h
  convert h using 1
  congr 1
  funext x
  unfold phase
  push_cast
  congr 1
  ring

/-- The identity cusp supplies exactly the diagonal term delta(m,n)*phi(y). -/
theorem cosetIntegral_identity {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) (y : ℝ) (hy : 0 < y) :
    cosetIntegral χ m n φ y hy (PoincareSeries.coset (1 : Gamma0 q)) =
      if m = n then φ y else 0 := by
  unfold cosetIntegral cosetIntegrand
  simp_rw [PoincareSeries.term_coset, PoincareSeries.matrixTerm, map_one, inv_one,
    one_mul, Subgroup.coe_one, one_smul, seed_eq_phase, point_re, point_im]
  have hfun : (fun x : ℝ => phase ((n : ℝ)*x)*φ y*phase (-(m : ℝ)*x)) =
      (fun x : ℝ => phase (((n-m : ℤ) : ℝ)*x)*φ y) := by
    funext x
    have hp : phase ((n : ℝ)*x)*phase (-(m : ℝ)*x) = phase (((n-m : ℤ) : ℝ)*x) := by
      rw [← phase_add]
      congr 1
      push_cast
      ring
    linear_combination φ y * hp
  rw [hfun, intervalIntegral.integral_mul_const, integral_phase_int]
  simp [sub_eq_zero, eq_comm]

/-- The complete geometric Fourier expansion of the genuine Poincare series. -/
theorem fourier_expansion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a : ℝ} (ha : 0 < a) (hs : ∀ t < a, φ t = 0)
    (y : ℝ) (hy : 0 < y) :
    fourierCoefficient χ m n φ y hy = (if m = n then φ y else 0) +
      ∑' r : ℕ+, KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ
        (m : ZMod (q*(r : ℕ))) (n : ZMod (q*(r : ℕ))) *
          ∫ v : ℝ, kernel m n φ ((q*(r : ℕ) : ℕ) : ℝ) y v := by
  let F := cosetIntegral χ m n φ y hy
  have hF : Summable F := summable_of_hasFiniteSupport (finite_cosetIntegral_support χ m n φ ha hs y hy)
  have hG : Summable (fun u : GeometricIndex q => F (indexCoset u)) :=
    hF.comp_injective (indexCoset_bijective q).injective
  have hP : Summable (fun u : PositiveIndex q => F (positiveCoset u)) :=
    hF.comp_injective positiveCoset_injective
  rw [fourierCoefficient_eq_tsum χ m n φ hφ ha hs y hy]
  rw [← (geometricEquiv q).tsum_eq F]
  change (∑' u : GeometricIndex q, F (indexCoset u)) = _
  rw [(hG.comp_injective Sum.inl_injective).tsum_sum (hG.comp_injective Sum.inr_injective)]
  change (∑' _ : Unit, F (PoincareSeries.coset 1)) + (∑' u : PositiveIndex q, F (positiveCoset u)) = _
  have hid : F (PoincareSeries.coset 1) = if m = n then φ y else 0 :=
    cosetIntegral_identity χ m n φ y hy
  rw [tsum_fintype, Fintype.sum_unique, hid]
  congr 1
  change (∑' u : (Σ r : ℕ+, (ZMod (q*(r : ℕ)))ˣ × ℤ), F (positiveCoset u)) = _
  rw [hP.tsum_sigma]
  apply tsum_congr
  intro r
  have hr := hP.sigma_factor r
  rw [hr.tsum_prod, tsum_fintype]
  simpa only [F, cosetIntegral, cosetIntegrand, positiveCoset, positiveRepresentative,
    PoincareSeries.term_coset, Nat.cast_mul] using
      fixed_modulus_fourier_integrals (r := (r : ℕ)) χ m n φ hφ ha hs y hy

/-- The geometric kernel vanishes identically above the exact modulus cutoff. -/
theorem kernel_eq_zero_of_large_modulus (m n : ℤ) (φ : ℝ → ℂ) {a c y : ℝ}
    (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (hc : c ≠ 0) (hy : 0 < y)
    (hlarge : 1/a < c^2*y) (v : ℝ) : kernel m n φ c y v = 0 := by
  by_contra h
  exact (not_le_of_gt hlarge) (kernel_support_modulus_bound m n φ ha hs hc hy h)

/-- Finitely many positive natural multiples q*r satisfy the exact support cutoff. -/
theorem finite_modulus_cutoff (q : ℕ) [NeZero q] {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    Set.Finite {r : ℕ+ | ((q*(r : ℕ) : ℕ) : ℝ)^2*y ≤ 1/a} := by
  let B := 1/(a*y*(q : ℝ)^2)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (B+1)
  apply ((Set.finite_Iic N).preimage
    (show Function.Injective (fun r : ℕ+ => (r : ℕ)) from Subtype.val_injective).injOn).subset
  intro r hr
  have hr2 : (r : ℝ)^2 ≤ B := by
    apply (le_div_iff₀ (mul_pos (mul_pos ha hy) (sq_pos_of_pos hq))).mpr
    have h := (le_div_iff₀ ha).mp hr
    push_cast at h
    nlinarith
  have hrB : (r : ℝ) ≤ B+1 := by nlinarith [sq_nonneg ((r : ℝ)-1)]
  change (r : ℕ) ≤ N
  exact_mod_cast hrB.trans hN.le

/-- The off-diagonal expansion is genuinely a finite sum at each positive height. -/
theorem finite_offDiagonal_support {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (y : ℝ) (hy : 0 < y) :
    Set.Finite (Function.support (fun r : ℕ+ =>
      KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ (m : ZMod (q*(r : ℕ))) (n : ZMod (q*(r : ℕ))) *
        ∫ v : ℝ, kernel m n φ ((q*(r : ℕ) : ℕ) : ℝ) y v)) := by
  apply (finite_modulus_cutoff q ha hy).subset
  intro r hr
  by_contra h
  have hc : ((q*(r : ℕ) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (NeZero.ne q) r.ne_zero
  have hz : kernel m n φ ((q*(r : ℕ) : ℕ) : ℝ) y = fun _ => 0 := by
    funext v
    exact kernel_eq_zero_of_large_modulus m n φ ha hs hc hy (lt_of_not_ge h) v
  apply hr
  dsimp
  rw [hz]
  simp

/-- Absolute convergence of the full off-diagonal formula is a consequence of finite support. -/
theorem summable_norm_offDiagonal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hs : ∀ t < a, φ t = 0) (y : ℝ) (hy : 0 < y) :
    Summable (fun r : ℕ+ => ‖KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ
      (m : ZMod (q*(r : ℕ))) (n : ZMod (q*(r : ℕ))) *
        ∫ v : ℝ, kernel m n φ ((q*(r : ℕ) : ℕ) : ℝ) y v‖) := by
  apply summable_of_hasFiniteSupport
  apply (finite_offDiagonal_support χ m n φ ha hs y hy).subset
  intro r hr
  exact fun h => hr ((congrArg norm h).trans norm_zero)

/-- Literal positive moduli divisible by the level, equivalent to r>0 via c=q*r. -/
def LevelModulus (q : ℕ) := {c : ℕ // 0 < c ∧ q ∣ c}

def multipleModulus (q : ℕ) [NeZero q] (r : ℕ+) : LevelModulus q :=
  ⟨q*(r : ℕ), Nat.mul_pos (NeZero.pos q) r.pos, dvd_mul_right q (r : ℕ)⟩

theorem multipleModulus_bijective (q : ℕ) [NeZero q] : Function.Bijective (multipleModulus q) := by
  constructor
  · intro r s h
    apply Subtype.ext
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos q) (congrArg Subtype.val h)
  · rintro ⟨c,hc,hqc⟩
    obtain ⟨r,hr⟩ := hqc
    have hp : 0 < r := by rw [hr] at hc; exact Nat.pos_of_mul_pos_left hc
    exact ⟨⟨r,hp⟩, Subtype.ext hr.symm⟩

def levelModulusEquiv (q : ℕ) [NeZero q] : ℕ+ ≃ LevelModulus q :=
  Equiv.ofBijective (multipleModulus q) (multipleModulus_bijective q)

/-- The same geometric term indexed by a literal positive modulus divisible by q. -/
def modulusTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℤ) (φ : ℝ → ℂ)
    (y : ℝ) (c : LevelModulus q) : ℂ :=
  let : NeZero c.val := ⟨Nat.ne_of_gt c.property.1⟩
  (∑ d : (ZMod c.val)ˣ, coefficient χ c.property.2 m n d) *
    ∫ v : ℝ, kernel m n φ c.val y v

theorem modulusTerm_multiple {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m n : ℤ) (φ : ℝ → ℂ) (y : ℝ) (r : ℕ+) :
    modulusTerm χ m n φ y (multipleModulus q r) =
      KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ
        (m : ZMod (q*(r : ℕ))) (n : ZMod (q*(r : ℕ))) *
          ∫ v : ℝ, kernel m n φ ((q*(r : ℕ) : ℕ) : ℝ) y v := by
  change (∑ d : (ZMod (q*(r : ℕ)))ˣ, coefficient χ (dvd_mul_right q (r : ℕ)) m n d) *
    (∫ v : ℝ, kernel m n φ ((q*(r : ℕ) : ℕ) : ℝ) y v) = _
  rw [sum_coefficient]

/-- Equivalent literal c>0,q|c indexing of the full geometric Fourier expansion. -/
theorem fourier_expansion_level_moduli {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a : ℝ} (ha : 0 < a) (hs : ∀ t < a, φ t = 0)
    (y : ℝ) (hy : 0 < y) :
    fourierCoefficient χ m n φ y hy = (if m = n then φ y else 0) +
      ∑' c : LevelModulus q, modulusTerm χ m n φ y c := by
  rw [fourier_expansion χ m n φ hφ ha hs y hy]
  congr 1
  have he := (levelModulusEquiv q).tsum_eq (modulusTerm χ m n φ y)
  simpa only [levelModulusEquiv, Equiv.ofBijective_apply, modulusTerm_multiple] using he

/-- Smooth compact positive-y seeds satisfy the exact geometric expansion hypotheses. -/
theorem compact_seed_fourier_expansion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m n : ℤ)
    (φ : ℝ → ℂ) {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Set.Icc a b)
    (hφ : ContDiff ℝ ∞ φ) (y : ℝ) (hy : 0 < y) :
    fourierCoefficient χ m n φ y hy = (if m = n then φ y else 0) +
      ∑' r : ℕ+, KloostermanPoisson.twistedKloosterman (r := (r : ℕ)) χ
        (m : ZMod (q*(r : ℕ))) (n : ZMod (q*(r : ℕ))) *
          ∫ v : ℝ, kernel m n φ ((q*(r : ℕ) : ℕ) : ℝ) y v := by
  apply fourier_expansion χ m n φ hφ.continuous ha ?_ y hy
  intro t ht
  by_contra h
  exact (not_le_of_gt ht) (hs h).1

end DirichletWeylBound.PoincareFourier
