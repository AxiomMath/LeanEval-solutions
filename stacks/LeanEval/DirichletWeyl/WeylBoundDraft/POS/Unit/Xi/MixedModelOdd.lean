module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MixedModel
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MixedModelS
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Shim1Strip

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ O1a-ii′: the odd mixed-model route to `pairingCoeffOdd_orbit`

Odd analogue of `MixedModel.lean`.  The odd kernel (`TernaryThetaRectangularVectorKernel.normalized`, weight `v^{3/2}`,
polynomial factor `−δ`) has Poisson terms equal to the even ones (`kernelPoissonTerm`) times the extra factor
`i (Cτ − m/2) y / v` (Fourier transform of `u e^{-π a u²}` is `(iκ/a) a^{-1/2} e^{-πκ²/a}`; `a = v/y²`, `κ = Cτ − m/2`).
We group them into the same classes `v = (2C, −m) ∈ ℤ²` and prove `pairingCoeffOdd_orbit` from per-class laws
(`PclOdd_T` proved, `PclOdd_S`, `PclOdd_neg`, `PclOdd_zero_mode`, and the analytic leaves sorried).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open HyperbolicQuotient UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open scoped Classical MatrixGroups Matrix

variable {q : ℕ} [NeZero q]

/-- The odd analogue of `pairingCoeff`: `x`-frequency-1 coefficient (height `y`) of the projected odd kernel paired
with `G`, at `τ`, with the odd weight `v^{-1/2}`. -/
def pairingCoeffOdd (N : ℕ) [NeZero N] (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ) (τ : ℍ) : ℂ :=
  (AffineCompactAdjoint.oddWeight τ : ℂ) * ∑ r, star (G r τ) *
    UnitIntervalFourier.coeff
      (fun x => TernaryThetaAffineProjectedKernels.odd N r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ) 1

/-! ### Odd Gaussian Poisson summation -/

/-- Poisson summation for `(S − B) · (complex-linear-phase Gaussian)` on the coset `B ∈ β + 2ℤ`:
the odd analogue of `gauss_poisson`; the extra factor on the dual side is `−i (γ − m/2)/a`. -/
theorem gauss_poisson_odd (γ : ℂ) {a : ℝ} (ha : 0 < a) (β S : ℝ) :
    ∑' n : ℤ, ((S : ℂ) - ((β : ℂ) + 2 * n)) *
        Complex.exp (2 * Real.pi * Complex.I * γ * ((β : ℂ) + 2 * n) - Real.pi * a * ((β : ℂ) + 2 * n - S) ^ 2) =
      ((1 / (2 * Real.sqrt a) : ℝ) : ℂ) * ∑' m : ℤ, (-Complex.I * (γ - (m : ℂ) / 2) / a) *
        (Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / 2 * β)) *
          Complex.exp (2 * Real.pi * Complex.I * (γ - (m : ℂ) / 2) * S) *
          Complex.exp (-Real.pi * (γ - (m : ℂ) / 2) ^ 2 / a)) := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set z0 : ℂ := 2 * γ + 2 * Complex.I * a * ((β : ℂ) - S) with hz0
  set τ0 : ℂ := 4 * Complex.I * a with hτ0
  set c0 : ℂ := 2 * Real.pi * Complex.I * γ * β - Real.pi * a * ((β : ℂ) - S) ^ 2 with hc0
  have hτ0ne : τ0 ≠ 0 := by simp only [hτ0]; exact mul_ne_zero (mul_ne_zero (by norm_num) hI) haC
  have hτim : 0 < τ0.im := by simp [hτ0]; exact ha
  have hτ'im : 0 < (-1 / τ0).im := by
    have : -1 / τ0 = Complex.I * (1 / (4 * a) : ℝ) := by
      simp only [hτ0]; push_cast; field_simp; linear_combination (-1 : ℂ) * Complex.I_sq
    rw [this]; simp; positivity
  have h1 : ∀ n : ℤ, Complex.exp (2 * Real.pi * Complex.I * γ * ((β : ℂ) + 2 * n) -
      Real.pi * a * ((β : ℂ) + 2 * n - S) ^ 2) = Complex.exp c0 * jacobiTheta₂_term n z0 τ0 := by
    intro n
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    simp only [hz0, hτ0, hc0]
    linear_combination (-4 * Real.pi * a * (n * ((β : ℂ) - S) + n ^ 2)) * Complex.I_sq
  have hΘ := hasSum_jacobiTheta₂_term z0 hτim
  have hΘ' := hasSum_jacobiTheta₂'_term z0 hτim
  have hΘt := hasSum_jacobiTheta₂_term (z0 / τ0) hτ'im
  have hΘt' := hasSum_jacobiTheta₂'_term (z0 / τ0) hτ'im
  set w : ℂ := (β : ℂ) - S with hw
  have hL : HasSum (fun n : ℤ => ((S : ℂ) - ((β : ℂ) + 2 * n)) *
        Complex.exp (2 * Real.pi * Complex.I * γ * ((β : ℂ) + 2 * n) - Real.pi * a * ((β : ℂ) + 2 * n - S) ^ 2))
      (-w * Complex.exp c0 * jacobiTheta₂ z0 τ0 - Complex.exp c0 / (Real.pi * Complex.I) * jacobiTheta₂' z0 τ0) := by
    have := (hΘ.mul_left (-w * Complex.exp c0)).sub (hΘ'.mul_left (Complex.exp c0 / (Real.pi * Complex.I)))
    have hf : ∀ n : ℤ, ((S : ℂ) - ((β : ℂ) + 2 * n)) *
        Complex.exp (2 * Real.pi * Complex.I * γ * ((β : ℂ) + 2 * n) - Real.pi * a * ((β : ℂ) + 2 * n - S) ^ 2) =
        -w * Complex.exp c0 * jacobiTheta₂_term n z0 τ0 -
          Complex.exp c0 / (Real.pi * Complex.I) * jacobiTheta₂'_term n z0 τ0 := by
      intro n
      rw [h1, jacobiTheta₂'_term]
      have : (S : ℂ) - ((β : ℂ) + 2 * n) = -w - 2 * n := by rw [hw]; ring
      rw [this]
      field_simp
    exact Eq.mpr (congrArg (fun f => HasSum f _) (funext hf)) this
  have hP : (1 / (-Complex.I * τ0) ^ (1 / 2 : ℂ)) = ((1 / (2 * Real.sqrt a) : ℝ) : ℂ) := by
    have h3 : (-Complex.I * τ0) = ((4 * a : ℝ) : ℂ) := by
      simp only [hτ0]; push_cast; linear_combination (-4 * (a : ℂ)) * Complex.I_sq
    rw [h3]
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_cpow (by positivity)]
    have hs : (4 * a) ^ (1 / 2 : ℝ) = 2 * Real.sqrt a := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]; push_cast; rfl
  set E : ℂ := Complex.exp (-Real.pi * Complex.I * z0 ^ 2 / τ0) with hE
  set P : ℂ := ((1 / (2 * Real.sqrt a) : ℝ) : ℂ) with hPdef
  have hΘeq : jacobiTheta₂ z0 τ0 = P * E * jacobiTheta₂ (z0 / τ0) (-1 / τ0) := by
    rw [jacobiTheta₂_functional_equation, hP]
  have hΘ'eq : jacobiTheta₂' z0 τ0 = P * E / τ0 *
      (jacobiTheta₂' (z0 / τ0) (-1 / τ0) - 2 * Real.pi * Complex.I * z0 * jacobiTheta₂ (z0 / τ0) (-1 / τ0)) := by
    rw [jacobiTheta₂'_functional_equation, hP]
  have hR := (((hΘt.mul_left (-w + 2 * z0 / τ0)).sub (hΘt'.mul_left (1 / (Real.pi * Complex.I * τ0)))).mul_left
    (E * Complex.exp c0))
  have key : ∀ m : ℤ, (-Complex.I * (γ - (m : ℂ) / 2) / a) *
        (Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / 2 * β)) *
          Complex.exp (2 * Real.pi * Complex.I * (γ - (m : ℂ) / 2) * S) *
          Complex.exp (-Real.pi * (γ - (m : ℂ) / 2) ^ 2 / a)) =
      (E * Complex.exp c0) * ((-w + 2 * z0 / τ0) * jacobiTheta₂_term m (z0 / τ0) (-1 / τ0) -
        1 / (Real.pi * Complex.I * τ0) * jacobiTheta₂'_term m (z0 / τ0) (-1 / τ0)) := by
    intro m
    have hev : Complex.exp c0 * (E * jacobiTheta₂_term m (z0 / τ0) (-1 / τ0)) =
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / 2 * β)) *
          Complex.exp (2 * Real.pi * Complex.I * (γ - (m : ℂ) / 2) * S) *
          Complex.exp (-Real.pi * (γ - (m : ℂ) / 2) ^ 2 / a) := by
      rw [hE, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [hz0, hτ0, hc0, hw]
      field_simp
      ring_nf
      simp only [Complex.I_sq, Complex.I_pow_four]
      ring
    have hlin : (-w + 2 * z0 / τ0) - 1 / (Real.pi * Complex.I * τ0) * (2 * Real.pi * Complex.I * m) =
        -Complex.I * (γ - (m : ℂ) / 2) / a := by
      simp only [hz0, hτ0, hw]
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    have : (E * Complex.exp c0) * ((-w + 2 * z0 / τ0) * jacobiTheta₂_term m (z0 / τ0) (-1 / τ0) -
        1 / (Real.pi * Complex.I * τ0) * jacobiTheta₂'_term m (z0 / τ0) (-1 / τ0)) =
        (Complex.exp c0 * (E * jacobiTheta₂_term m (z0 / τ0) (-1 / τ0))) *
          ((-w + 2 * z0 / τ0) - 1 / (Real.pi * Complex.I * τ0) * (2 * Real.pi * Complex.I * m)) := by
      rw [jacobiTheta₂'_term]; ring
    rw [this, hlin, hev]
    ring
  rw [hL.tsum_eq, tsum_congr key, hR.tsum_eq, hΘeq, hΘ'eq]
  field_simp
  ring

/-! ### Classes of odd Poisson terms -/

/-- The `(a, c, m)` term of the Poisson-transformed *odd* kernel: the even term times `i (Cτ − m/2) y/v`. -/
def kernelPoissonTermOdd (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (a c m : ℤ) : ℂ :=
  (Complex.I * (((s.2.2.val : ℂ) / 2 + 2 * N * c) * (τ : ℂ) - (m : ℂ) / 2) * ((z.im / τ.im : ℝ) : ℂ)) *
    kernelPoissonTerm N s z τ a c m

/-! ### The odd theta kernel in lattice-Poisson form -/

theorem ampl_true_mul_e (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (w : Fin 3 → ℤ) :
    ampl N true s z τ.im w * e (quadForm (cosetPt N s w) * τ.re) =
      ((-delta z (cosetPt N s w) : ℝ) : ℂ) * poissonTerm N s z τ w := by
  simp only [ampl, TernaryThetaCosetTranslation.e, negative_eq_neg_delta, poissonTerm]
  rw [mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, majorant_eq_quad_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem Knorm_true_eq (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    Knorm N true s z τ = ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      ∑' w : Fin 3 → ℤ, ((-delta z (cosetPt N s w) : ℝ) : ℂ) * poissonTerm N s z τ w := by
  rw [Knorm_eq]
  simp only [kfac]
  congr 1
  exact tsum_congr fun w => ampl_true_mul_e N s z τ w

theorem summable_odd_poissonTerm (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    Summable (fun w : Fin 3 → ℤ => ((-delta z (cosetPt N s w) : ℝ) : ℂ) * poissonTerm N s z τ w) := by
  refine Summable.of_norm ?_
  have := summable_ampl N true s z τ
  refine this.congr fun w => ?_
  rw [← ampl_true_mul_e, norm_mul, TernaryThetaFrequency.norm_e, mul_one]

theorem Knorm_true_iterated (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    Knorm N true s z τ = ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      ∑' a : ℤ, ∑' c : ℤ, ∑' b : ℤ, ((-delta z (cosetPt N s ![a, b, c]) : ℝ) : ℂ) * poissonTerm N s z τ ![a, b, c] := by
  rw [Knorm_true_eq]
  congr 1
  have hs := summable_odd_poissonTerm N s z τ
  rw [← triEquiv.symm.tsum_eq (fun w => ((-delta z (cosetPt N s w) : ℝ) : ℂ) * poissonTerm N s z τ w)]
  have hs' : Summable (fun p : ℤ × ℤ × ℤ => ((-delta z (cosetPt N s (triEquiv.symm p)) : ℝ) : ℂ) *
      poissonTerm N s z τ (triEquiv.symm p)) := (triEquiv.symm.summable_iff).mpr hs
  rw [hs'.tsum_prod]
  refine tsum_congr (fun a => ?_)
  rw [(hs'.prod_factor a).tsum_prod]
  rfl

theorem inner_poisson_odd (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (a c : ℤ) :
    ∑' b : ℤ, ((-delta z (cosetPt N s ![a, b, c]) : ℝ) : ℂ) * poissonTerm N s z τ ![a, b, c] =
      ((z.im / (2 * Real.sqrt τ.im) : ℝ) : ℂ) * ∑' m : ℤ, kernelPoissonTermOdd N s z τ a c m := by
  have hv := τ.im_pos
  have hy := z.im_pos
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set A : ℝ := (s.1.val : ℝ) / (4 * N) + 2 * N * a with hA
  set C : ℝ := (s.2.2.val : ℝ) / 2 + 2 * N * c with hC
  set β : ℝ := (s.2.1.val : ℝ) / (2 * N) with hβ
  set S : ℝ := C * Complex.normSq (z : ℂ) - 2 * A * z.re with hS
  set a' : ℝ := τ.im / z.im ^ 2 with ha'
  have ha'pos : 0 < a' := by positivity
  have h1 : ∀ b : ℤ, ((-delta z (cosetPt N s ![a, b, c]) : ℝ) : ℂ) * poissonTerm N s z τ ![a, b, c] =
      (-1 / (z.im : ℂ)) * (Complex.exp (2 * Real.pi * Complex.I * ((A ^ 2 : ℝ) : ℂ) * (τ : ℂ)) *
      (((S : ℂ) - ((β : ℂ) + 2 * b)) * Complex.exp (2 * Real.pi * Complex.I * ((C : ℂ) * τ) * ((β : ℂ) + 2 * b) -
        Real.pi * a' * ((β : ℂ) + 2 * b - S) ^ 2))) := by
    intro b
    have hd : delta z (cosetPt N s ![a, b, c]) = (S - (β + 2 * b)) / z.im := by
      simp [delta, cosetPt, hS, hA, hC, hβ]
      try ring
    have hq : quadForm (cosetPt N s ![a, b, c]) = A ^ 2 + (β + 2 * b) * C := by
      simp [quadForm, cosetPt, hA, hC, hβ]
      try ring
    have hyC : (z.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    rw [poissonTerm, hd, hq, Complex.ofReal_exp]
    have e2 : Complex.exp (2 * Real.pi * Complex.I * ((A ^ 2 + (β + 2 * b) * C : ℝ) : ℂ) * (τ : ℂ)) *
        Complex.exp (((-Real.pi * τ.im * ((S - (β + 2 * b)) / z.im) ^ 2 : ℝ)) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * ((A ^ 2 : ℝ) : ℂ) * (τ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((C : ℂ) * τ) * ((β : ℂ) + 2 * b) -
            Real.pi * a' * ((β : ℂ) + 2 * b - S) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [ha']
      push_cast
      field_simp
      ring
    rw [e2]
    push_cast
    field_simp
  simp_rw [h1]
  rw [tsum_mul_left, tsum_mul_left, gauss_poisson_odd ((C : ℂ) * τ) ha'pos β S]
  have hs : Real.sqrt a' = Real.sqrt τ.im / z.im := by
    rw [ha', Real.sqrt_div hv.le, Real.sqrt_sq hy.le]
  have hcoef : (((1 / (2 * Real.sqrt a') : ℝ) : ℂ)) = ((z.im / (2 * Real.sqrt τ.im) : ℝ) : ℂ) := by
    congr 1
    rw [hs]
    have : Real.sqrt τ.im ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    field_simp
  rw [hcoef]
  have hsum : ∀ (P E1 : ℂ) (T : ℤ → ℂ), (-1 / (z.im : ℂ)) * (E1 * (P * ∑' m, T m)) =
      P * ∑' m, ((-1 / (z.im : ℂ)) * (E1 * T m)) := by
    intro P E1 T
    rw [tsum_mul_left, tsum_mul_left]; ring
  rw [hsum]
  congr 1
  refine tsum_congr (fun m => ?_)
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hvC : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hyC : (z.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have ha'C : (a' : ℂ) ≠ 0 := by exact_mod_cast ha'pos.ne'
  have hkpt : Complex.exp (2 * Real.pi * Complex.I * ((A ^ 2 : ℝ) : ℂ) * (τ : ℂ)) *
      (Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / 2 * β)) *
        Complex.exp (2 * Real.pi * Complex.I * ((C : ℂ) * τ - (m : ℂ) / 2) * S) *
        Complex.exp (-Real.pi * ((C : ℂ) * τ - (m : ℂ) / 2) ^ 2 / a')) =
      kernelPoissonTerm N s z τ a c m := by
    rw [kernelPoissonTerm]
    simp only [← Complex.exp_add]
    congr 1
    simp only [ha', hS, hA, hC, hβ]
    push_cast
    field_simp
    ring
  have hodd : kernelPoissonTermOdd N s z τ a c m =
      (Complex.I * (((C : ℂ) * τ - (m : ℂ) / 2)) * ((z.im / τ.im : ℝ) : ℂ)) * kernelPoissonTerm N s z τ a c m := by
    unfold kernelPoissonTermOdd
    simp only [hC]
    push_cast
    ring
  rw [hodd, ← hkpt]
  have : (-1 / (z.im : ℂ)) * (-Complex.I * ((C : ℂ) * τ - (m : ℂ) / 2) / a') =
      Complex.I * (((C : ℂ) * τ - (m : ℂ) / 2)) * ((z.im / τ.im : ℝ) : ℂ) := by
    simp only [ha']
    push_cast
    field_simp
  linear_combination (Complex.exp (2 * Real.pi * Complex.I * ((A ^ 2 : ℝ) : ℂ) * (τ : ℂ)) *
    (Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / 2 * β)) *
        Complex.exp (2 * Real.pi * Complex.I * ((C : ℂ) * τ - (m : ℂ) / 2) * S) *
        Complex.exp (-Real.pi * ((C : ℂ) * τ - (m : ℂ) / 2) ^ 2 / a'))) * this

/-- A uniform (in `|x| ≤ X`) summable Gaussian majorant of the dual Poisson terms. -/
theorem exists_dual_majorant' (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (θ X u v y : ℝ) (hθ : 0 < θ)
    (hv : 0 < v) (hy : 0 < y) :
    ∃ M : ℤ × ℤ × ℤ → ℝ, Summable M ∧ ∀ x : ℝ, |x| ≤ X → ∀ a c m : ℤ,
      Real.exp (-θ * dualQ v y u x ((s.1.val : ℝ) / (4 * N) + 2 * N * a)
        ((s.2.2.val : ℝ) / 2 + 2 * N * c) ((m : ℝ) / 2)) ≤ M (a, c, m) := by
  set α := min v (min (v * y ^ 2 / 2) (y ^ 2 / (2 * v))) with hα
  have hα0 : 0 < α := lt_min hv (lt_min (by positivity) (by positivity))
  set Λ : ℝ := 9 + X ^ 2 + 8 * u ^ 2 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set K0 : ℝ := (s.1.val : ℝ) ^ 2 + (s.2.2.val : ℝ) ^ 2 with hK0
  set γ : ℝ := θ * (α / Λ) with hγ
  have hγ0 : 0 < γ := by positivity
  refine ⟨fun p => Real.exp (γ * K0) * Real.exp (-γ * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2)),
    (summable_gauss3 hγ0).mul_left _, ?_⟩
  intro x hx a c m
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hx2 : x ^ 2 ≤ X ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hx) (le_of_abs_le hx); exact this
  have h1 := dual_real_bound (N : ℝ) (s.1.val : ℝ) (s.2.2.val : ℝ) X u x
    ((s.1.val : ℝ) / (4 * N) + 2 * N * a) ((s.2.2.val : ℝ) / 2 + 2 * N * c) ((m : ℝ) / 2) a c m hN hx2 rfl rfl rfl
  have h2 := dualQ_lower v y u x ((s.1.val : ℝ) / (4 * N) + 2 * N * a) ((s.2.2.val : ℝ) / 2 + 2 * N * c)
    ((m : ℝ) / 2) hv hy
  beta_reduce
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set Q := dualQ v y u x ((s.1.val : ℝ) / (4 * N) + 2 * N * a) ((s.2.2.val : ℝ) / 2 + 2 * N * c) ((m : ℝ) / 2)
  set T := (((s.1.val : ℝ) / (4 * N) + 2 * N * a) - ((s.2.2.val : ℝ) / 2 + 2 * N * c) * x) ^ 2 +
    ((s.2.2.val : ℝ) / 2 + 2 * N * c) ^ 2 + (((s.2.2.val : ℝ) / 2 + 2 * N * c) * u - (m : ℝ) / 2) ^ 2
  -- Λ T + K0 ≥ a²+c²+m², α T ≤ Q
  have h3 : (α / Λ) * ((a : ℝ) ^ 2 + (c : ℝ) ^ 2 + (m : ℝ) ^ 2) ≤ (α / Λ) * (Λ * T + K0) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (α / Λ) * (Λ * T + K0) = α * T + (α / Λ) * K0 := by field_simp
  have h5 : 0 ≤ Q := le_trans (by positivity) h2
  have : (α / Λ) * ((a : ℝ) ^ 2 + (c : ℝ) ^ 2 + (m : ℝ) ^ 2) ≤ Q + (α / Λ) * K0 := by linarith
  have h6 := mul_le_mul_of_nonneg_left this hθ.le
  rw [hγ]
  linarith [h6]

theorem aux_real_bound (c Q : ℝ) (hc : 0 ≤ c) (hQ : 0 ≤ Q) :
    (1 + c * Q) * Real.exp (-(2 * Real.pi) * Q) ≤ (1 + c / Real.pi) * Real.exp (-Real.pi * Q) := by
  have hpi := Real.pi_pos
  have h1 : Real.exp (-(2 * Real.pi) * Q) = Real.exp (-Real.pi * Q) * Real.exp (-Real.pi * Q) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-Real.pi * Q) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h3 : Q * Real.exp (-Real.pi * Q) ≤ 1 / Real.pi := by
    have := Real.add_one_le_exp (Real.pi * Q)
    have h4 : Real.exp (Real.pi * Q) * Real.exp (-Real.pi * Q) = 1 := by
      rw [← Real.exp_add]; simp
    rw [le_div_iff₀ hpi]
    nlinarith [Real.exp_pos (-Real.pi * Q), mul_le_mul_of_nonneg_right (show Real.pi * Q ≤ Real.exp (Real.pi * Q) by linarith)
      (Real.exp_pos (-Real.pi * Q)).le]
  have hE := Real.exp_pos (-Real.pi * Q)
  rw [h1]
  have : c * Q * (Real.exp (-Real.pi * Q) * Real.exp (-Real.pi * Q)) ≤ c / Real.pi * Real.exp (-Real.pi * Q) := by
    calc c * Q * (Real.exp (-Real.pi * Q) * Real.exp (-Real.pi * Q)) = c * (Q * Real.exp (-Real.pi * Q)) * Real.exp (-Real.pi * Q) := by ring
      _ ≤ c * (1 / Real.pi) * 1 * Real.exp (-Real.pi * Q) := by
        have := mul_le_mul_of_nonneg_left h3 hc
        have h5 : c * (Q * Real.exp (-Real.pi * Q)) * Real.exp (-Real.pi * Q) ≤ c * (1 / Real.pi) * Real.exp (-Real.pi * Q) :=
          mul_le_mul_of_nonneg_right this hE.le
        linarith
      _ = c / Real.pi * Real.exp (-Real.pi * Q) := by ring
  nlinarith [mul_le_mul_of_nonneg_left h2 hE.le]

theorem norm_kernelPoissonTermOdd_le (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y)
    (τ : ℍ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℍ, z.im = y → ∀ a c m : ℤ, ‖kernelPoissonTermOdd N s z τ a c m‖ ≤
      K * Real.exp (-Real.pi * dualQ τ.im z.im τ.re z.re
        ((s.1.val : ℝ) / (4 * N) + 2 * N * a) ((s.2.2.val : ℝ) / 2 + 2 * N * c) ((m : ℝ) / 2)) := by
  have hv := τ.im_pos
  set α := min τ.im (min (τ.im * y ^ 2 / 2) (y ^ 2 / (2 * τ.im))) with hα
  have hα0 : 0 < α := lt_min hv (lt_min (by positivity) (by positivity))
  set c0 : ℝ := (1 + τ.im ^ 2) / α with hc0
  have hc00 : 0 ≤ c0 := by positivity
  refine ⟨y / τ.im * (1 + c0 / Real.pi), by positivity, fun z hz a c m => ?_⟩
  subst hz
  set A : ℝ := (s.1.val : ℝ) / (4 * N) + 2 * N * a with hA
  set C : ℝ := (s.2.2.val : ℝ) / 2 + 2 * N * c with hC
  set k : ℝ := (m : ℝ) / 2 with hk
  set Q := dualQ τ.im z.im τ.re z.re A C k with hQ
  have hlow := dualQ_lower τ.im z.im τ.re z.re A C k hv hy
  have hQ0 : 0 ≤ Q := by
    refine le_trans ?_ hlow
    positivity
  set κ : ℂ := ((s.2.2.val : ℂ) / 2 + 2 * N * c) * (τ : ℂ) - (m : ℂ) / 2 with hκdef
  have hκ : κ = ⟨C * τ.re - k, C * τ.im⟩ := by
    have h0 : κ = (C : ℂ) * (τ : ℂ) - (k : ℂ) := by
      simp only [hκdef, hC, hk]; push_cast; ring
    rw [h0]
    apply Complex.ext <;> simp
  have hκ2 : ‖κ‖ ^ 2 = (C * τ.re - k) ^ 2 + (C * τ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hκ]; simp; ring
  have hκle : ‖κ‖ ≤ 1 + c0 * Q := by
    have h1 : ‖κ‖ ≤ 1 + ‖κ‖ ^ 2 := by nlinarith [sq_nonneg (‖κ‖ - 1)]
    have h2 : ‖κ‖ ^ 2 ≤ c0 * Q := by
      rw [hκ2, hc0, div_mul_eq_mul_div, le_div_iff₀ hα0]
      have h3 : α * ((C * τ.re - k) ^ 2 + C ^ 2) ≤ Q := by
        refine le_trans ?_ hlow
        nlinarith [sq_nonneg (A - C * z.re), mul_nonneg hα0.le (sq_nonneg (A - C * z.re))]
      nlinarith [sq_nonneg (C * τ.re - k), sq_nonneg C, sq_nonneg τ.im, mul_nonneg (sq_nonneg τ.im) (sq_nonneg C),
        mul_nonneg hα0.le (mul_nonneg (sq_nonneg τ.im) (sq_nonneg C)), mul_nonneg hα0.le (sq_nonneg (C * τ.re - k))]
    linarith
  have hnorm : ‖kernelPoissonTermOdd N s z τ a c m‖ = ‖κ‖ * (z.im / τ.im) * Real.exp (-(2 * Real.pi) * Q) := by
    unfold kernelPoissonTermOdd
    rw [norm_mul, norm_mul, norm_mul, norm_kernelPoissonTerm, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hnorm]
  have := aux_real_bound c0 Q hc00 hQ0
  have hE := Real.exp_pos (-(2 * Real.pi) * Q)
  have hyv : 0 < z.im / τ.im := by positivity
  calc ‖κ‖ * (z.im / τ.im) * Real.exp (-(2 * Real.pi) * Q)
      ≤ (1 + c0 * Q) * (z.im / τ.im) * Real.exp (-(2 * Real.pi) * Q) := by gcongr
    _ = (z.im / τ.im) * ((1 + c0 * Q) * Real.exp (-(2 * Real.pi) * Q)) := by ring
    _ ≤ (z.im / τ.im) * ((1 + c0 / Real.pi) * Real.exp (-Real.pi * Q)) := by gcongr
    _ = _ := by ring

/-- The `a`-th term of the class `v = (2C, −m)` of the odd Poisson-transformed kernel. -/
def classTermOdd (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) (a : ℤ) : ℂ :=
  if (4 * (N : ℤ)) ∣ v 0 - (r.2.2.val : ℤ) then
    kernelPoissonTermOdd N r z τ a ((v 0 - (r.2.2.val : ℤ)) / (4 * N)) (-(v 1))
  else 0

/-- The class-`v` part of the odd theta kernel: `(y v / 2) Σ_a classTermOdd` (`v^{3/2} · y/(2√v)`). -/
def classKernelOdd (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) : ℂ :=
  ((z.im * τ.im / 2 : ℝ) : ℂ) * ∑' a : ℤ, classTermOdd N r z τ v a

/-- The class-`v` part of `pairingCoeffOdd`. -/
def PclOdd (N : ℕ) [NeZero N] (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ) (v : Fin 2 → ℤ) (τ : ℍ) : ℂ :=
  (AffineCompactAdjoint.oddWeight τ : ℂ) * ∑ r, star (G r τ) *
    UnitIntervalFourier.coeff
      (fun x => classKernelOdd N r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ v) 1

theorem classTermOdd_eq_of_dvd (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ)
    (a : ℤ) (hd : (4 * (N : ℤ)) ∣ v 0 - (s.2.2.val : ℤ)) :
    classTermOdd N s z τ v a = kernelPoissonTermOdd N s z τ a ((v 0 - (s.2.2.val : ℤ)) / (4 * N)) (-(v 1)) := by
  unfold classTermOdd; rw [if_pos hd]

theorem classTermOdd_clsIdx (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (p : ℤ × ℤ × ℤ) :
    classTermOdd N s z τ (clsIdx N s p).1 (clsIdx N s p).2 = kernelPoissonTermOdd N s z τ p.1 p.2.1 p.2.2 := by
  have hN : (4 * (N : ℤ)) ≠ 0 := by have := NeZero.ne N; omega
  obtain ⟨a, c, m⟩ := p
  have h0 : (clsIdx N s (a, c, m)).1 0 = (s.2.2.val : ℤ) + 4 * N * c := rfl
  have h1 : (clsIdx N s (a, c, m)).1 1 = -m := rfl
  rw [classTermOdd_eq_of_dvd _ _ _ _ _ _ (by rw [h0]; exact ⟨c, by ring⟩), h0, h1]
  show kernelPoissonTermOdd N s z τ a _ (- -m) = _
  rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ hN, neg_neg]

theorem classTermOdd_not_range (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ)
    (q : (Fin 2 → ℤ) × ℤ) (hq : q ∉ Set.range (clsIdx N s)) : classTermOdd N s z τ q.1 q.2 = 0 := by
  unfold classTermOdd
  rw [if_neg]
  exact fun hd => hq (mem_range_clsIdx N s q hd)

theorem rpow_three_halves_eq (v : ℝ) (hv : 0 < v) : v ^ (3 / 2 : ℝ) = v * Real.sqrt v := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hv.le (by norm_num)]
  norm_num

/-! ### L1 (odd decomposition) -/

/-- (i) pairing with the projected odd kernel = pairing with the unprojected `Knorm true`. -/
theorem pairingCoeffOdd_eq_theta (N : ℕ) [NeZero N] (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ)
    (hy : 0 < y) (τ : ℍ) (hG : (fun r => G r τ) ∈ FinitePermutationProjector.fixed (imageU N)) :
    pairingCoeffOdd N G y τ = (AffineCompactAdjoint.oddWeight τ : ℂ) * ∑ r, star (G r τ) *
      UnitIntervalFourier.coeff (fun x => Knorm N true r (zx y x) τ) 1 := by
  have hcont : ∀ r, Continuous (fun x : ℝ => Knorm N true r (zx y x) τ) := fun r =>
    (continuous_Knorm N true r).comp ((continuous_zx hy).prodMk continuous_const)
  set u : Residues (width N) (period N) → ℂ :=
    fun r => UnitIntervalFourier.coeff (fun x => Knorm N true r (zx y x) τ) 1 with hu
  have hle : TernaryThetaAffineSourceSpace.image N ≤ imageU N := fun h hh =>
    Subgroup.subset_closure (Or.inl hh)
  have hGf : (fun r => G r τ) ∈ FinitePermutationProjector.fixed (TernaryThetaAffineSourceSpace.image N) :=
    fun h r => hG ⟨h.val, hle h.property⟩ r
  have hE : ∀ r, UnitIntervalFourier.coeff
      (fun x => TernaryThetaAffineProjectedKernels.odd N r (zx y x) τ) 1 =
      FinitePermutationProjector.project (TernaryThetaAffineSourceSpace.image N) u r := by
    intro r
    have hf : (fun x => TernaryThetaAffineProjectedKernels.odd N r (zx y x) τ) = fun x =>
        (Fintype.card (TernaryThetaAffineSourceSpace.image N) : ℂ)⁻¹ *
          ∑ h : TernaryThetaAffineSourceSpace.image N, Knorm N true (h.val r) (zx y x) τ := by
      funext x
      simp only [TernaryThetaAffineProjectedKernels.odd, TernaryThetaAffineSourceSpace.project,
        FinitePermutationProjector.linear, LinearMap.coe_mk, AddHom.coe_mk, FinitePermutationProjector.project]
      rfl
    have hs := coeff_finset_sum (Finset.univ : Finset (TernaryThetaAffineSourceSpace.image N))
      (fun h x => Knorm N true (h.val r) (zx y x) τ) (fun h => hcont _) 1
    rw [hf, coeff_const_mul', hs]
    rfl
  unfold pairingCoeffOdd
  simp_rw [hE]
  congr 1
  have h1 := FinitePermutationProjector.project_self_adjoint (TernaryThetaAffineSourceSpace.image N) u (fun r => G r τ)
  rw [FinitePermutationProjector.project_eq_self _ hGf] at h1
  unfold FinitePermutationProjector.gram at h1
  simp only [Complex.star_def] at h1 ⊢
  refine Eq.trans (Finset.sum_congr rfl fun r _ => mul_comm _ _) (h1.trans (Finset.sum_congr rfl fun r _ => mul_comm _ _))

/-- (ii) the odd Poisson classes sum to the odd theta kernel (Poisson summation with the polynomial factor `−δ`). -/
theorem hasSum_classKernelOdd (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    HasSum (fun v => classKernelOdd N s z τ v) (Knorm N true s z τ) := by
  obtain ⟨M0, hM0, hb⟩ := exists_dual_majorant' N s Real.pi |z.re| τ.re τ.im z.im Real.pi_pos τ.im_pos z.im_pos
  obtain ⟨K, hK0, hKb'⟩ := norm_kernelPoissonTermOdd_le N s z.im z.im_pos τ
  have hKb := fun a c m => hKb' z rfl a c m
  have hT : Summable (fun p : ℤ × ℤ × ℤ => kernelPoissonTermOdd N s z τ p.1 p.2.1 p.2.2) := by
    refine Summable.of_norm_bounded (hM0.mul_left K) fun p => ?_
    refine (hKb p.1 p.2.1 p.2.2).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    exact hb z.re le_rfl p.1 p.2.1 p.2.2
  have hF : HasSum (fun q : (Fin 2 → ℤ) × ℤ => classTermOdd N s z τ q.1 q.2)
      (∑' p : ℤ × ℤ × ℤ, kernelPoissonTermOdd N s z τ p.1 p.2.1 p.2.2) := by
    rw [← (clsIdx_injective N s).hasSum_iff (fun q hq => classTermOdd_not_range N s z τ q hq)]
    have : ((fun q : (Fin 2 → ℤ) × ℤ => classTermOdd N s z τ q.1 q.2) ∘ clsIdx N s) =
        fun p : ℤ × ℤ × ℤ => kernelPoissonTermOdd N s z τ p.1 p.2.1 p.2.2 := funext (classTermOdd_clsIdx N s z τ)
    rw [this]; exact hT.hasSum
  have hG := (hF.prod_fiberwise (fun v => (hF.summable.prod_factor v).hasSum)).mul_left
    ((z.im * τ.im / 2 : ℝ) : ℂ)
  have hS : Knorm N true s z τ = ((z.im * τ.im / 2 : ℝ) : ℂ) *
      ∑' p : ℤ × ℤ × ℤ, kernelPoissonTermOdd N s z τ p.1 p.2.1 p.2.2 := by
    rw [Knorm_true_iterated]
    simp_rw [inner_poisson_odd, tsum_mul_left]
    rw [hT.tsum_prod]
    have hcoef : ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((z.im / (2 * Real.sqrt τ.im) : ℝ) : ℂ) =
        ((z.im * τ.im / 2 : ℝ) : ℂ) := by
      have hv := τ.im_pos
      have : Real.sqrt τ.im ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
      rw [← Complex.ofReal_mul, rpow_three_halves_eq _ hv]
      congr 1; field_simp
    rw [← mul_assoc, hcoef]
    congr 1
    refine tsum_congr fun a => ?_
    rw [(hT.prod_factor a).tsum_prod]
  rw [hS]
  exact hG

/-- (iii-a) uniform summable majorant for the odd Poisson terms on `x ∈ [0,1]`. -/
theorem exists_classTermOdd_bound (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y)
    (τ : ℍ) :
    ∃ M : (Fin 2 → ℤ) × ℤ → ℝ, Summable M ∧ ∀ v a (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      ‖classTermOdd N s (zx y x) τ v a‖ ≤ M (v, a) := by
  have hN : (4 * (N : ℤ)) ≠ 0 := by have := NeZero.ne N; omega
  obtain ⟨M0, hM0, hb⟩ := exists_dual_majorant' N s Real.pi 1 τ.re τ.im y Real.pi_pos τ.im_pos hy
  have hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, ∀ a c m : ℤ, ‖kernelPoissonTermOdd N s (zx y x) τ a c m‖ ≤
      K * Real.exp (-Real.pi * dualQ τ.im y τ.re x
        ((s.1.val : ℝ) / (4 * N) + 2 * N * a) ((s.2.2.val : ℝ) / 2 + 2 * N * c) ((m : ℝ) / 2)) := by
    obtain ⟨K, hK0, hKb⟩ := norm_kernelPoissonTermOdd_le N s y hy τ
    exact ⟨K, hK0, fun x a c m => by
      have := hKb (zx y x) (zx_im hy x) a c m
      rwa [zx_im hy, zx_re hy] at this⟩
  obtain ⟨K, hK0, hKb⟩ := hK
  let M : (Fin 2 → ℤ) × ℤ → ℝ := fun q =>
    if (4 * (N : ℤ)) ∣ q.1 0 - (s.2.2.val : ℤ) then
      K * M0 (q.2, (q.1 0 - (s.2.2.val : ℤ)) / (4 * N), -(q.1 1)) else 0
  have hcomp : M ∘ clsIdx N s = fun p => K * M0 p := by
    funext ⟨a, c, m⟩
    have h0 : (clsIdx N s (a, c, m)).1 0 = (s.2.2.val : ℤ) + 4 * N * c := rfl
    have h1 : (clsIdx N s (a, c, m)).1 1 = -m := rfl
    simp only [Function.comp, M]
    rw [if_pos (by rw [h0]; exact ⟨c, by ring⟩), h0, h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hN, neg_neg]
    rfl
  refine ⟨M, ?_, ?_⟩
  · rw [← (clsIdx_injective N s).summable_iff (f := M)]
    · rw [hcomp]; exact hM0.mul_left K
    · intro q hq
      simp only [M]
      rw [if_neg]
      exact fun hd => hq (mem_range_clsIdx N s q hd)
  · intro v a x hx
    by_cases hd : (4 * (N : ℤ)) ∣ v 0 - (s.2.2.val : ℤ)
    · rw [classTermOdd_eq_of_dvd _ _ _ _ _ _ hd]
      refine (hKb x a _ _).trans ?_
      have := hb x (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) a ((v 0 - (s.2.2.val : ℤ)) / (4 * N)) (-(v 1))
      simp only [M, if_pos hd]
      exact mul_le_mul_of_nonneg_left this hK0
    · unfold classTermOdd
      rw [if_neg hd, norm_zero]
      exact le_of_eq (if_neg hd).symm

theorem continuous_classTermOdd (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y) (τ : ℍ)
    (v : Fin 2 → ℤ) (a : ℤ) : Continuous (fun x : ℝ => classTermOdd N s (zx y x) τ v a) := by
  unfold classTermOdd
  split_ifs
  · unfold kernelPoissonTermOdd kernelPoissonTerm
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zx_re hy, zx_im hy]
    fun_prop
  · exact continuous_const

theorem coeff_classKernelOdd (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y) (τ : ℍ) :
    Summable (fun v => UnitIntervalFourier.coeff (fun x => classKernelOdd N s (zx y x) τ v) 1) ∧
      UnitIntervalFourier.coeff (fun x => Knorm N true s (zx y x) τ) 1 =
        ∑' v, UnitIntervalFourier.coeff (fun x => classKernelOdd N s (zx y x) τ v) 1 := by
  obtain ⟨M, hM, hb⟩ := exists_classTermOdd_bound N s y hy τ
  have hMv : Summable (fun v => ∑' a, M (v, a)) := hM.prod
  have hMa : ∀ v, Summable (fun a => M (v, a)) := fun v => hM.prod_factor v
  have hbd : ∀ v (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      ‖classKernelOdd N s (zx y x) τ v‖ ≤ (y * τ.im / 2) * ∑' a, M (v, a) := by
    intro v x hx
    unfold classKernelOdd
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [zx_im hy]; have := τ.im_pos; positivity), zx_im hy]
    gcongr
    exact tsum_of_norm_bounded (hMa v).hasSum (fun a => hb v a x hx)
  have hcont : ∀ v, ContinuousOn (fun x : ℝ => classKernelOdd N s (zx y x) τ v) (Icc 0 1) := by
    intro v
    unfold classKernelOdd
    simp_rw [zx_im hy]
    refine continuousOn_const.mul ?_
    refine continuousOn_tsum (u := fun a => M (v, a))
      (fun a => (continuous_classTermOdd N s y hy τ v a).continuousOn) (hMa v) (fun a x hx => hb v a x hx)
  have hfun : (fun x => Knorm N true s (zx y x) τ) = fun x => ∑' v, classKernelOdd N s (zx y x) τ v :=
    funext fun x => (hasSum_classKernelOdd N s _ τ).tsum_eq.symm
  refine ⟨UnitIntervalFourier.summable_coeff_of_bound _ 1 (fun v => (y * τ.im / 2) * ∑' a, M (v, a))
    (hMv.mul_left _) (fun i x hx => hbd i x (Ico_subset_Icc_self hx)) hcont, ?_⟩
  rw [hfun]
  exact UnitIntervalFourier.coeff_tsum_of_bound _ 1 (fun v => (y * τ.im / 2) * ∑' a, M (v, a))
    (hMv.mul_left _) (fun i x hx => hbd i x (Ico_subset_Icc_self hx)) hcont

/-- **L1 (odd decomposition).**  `pairingCoeffOdd = Σ'_{v ∈ ℤ²} PclOdd v`, with the family summable. -/
theorem pairingCoeffOdd_eq_tsum (F : ℍ → ℂ) (y : ℝ) (hy : 0 < y) (τ : ℍ) :
    Summable (fun v : Fin 2 → ℤ => PclOdd (q * q) (shintaniVecU true F) y v τ) ∧
      pairingCoeffOdd (q * q) (shintaniVecU true F) y τ =
        ∑' v : Fin 2 → ℤ, PclOdd (q * q) (shintaniVecU true F) y v τ := by
  have hG : (fun r => shintaniVecU (q := q) true F r τ) ∈ FinitePermutationProjector.fixed (imageU (q * q)) :=
    projectU_mem (q * q) _
  have h := fun r => coeff_classKernelOdd (q * q) r y hy τ
  have hs : ∀ r ∈ (Finset.univ : Finset (Residues (width (q * q)) (period (q * q)))), Summable (fun v : Fin 2 → ℤ =>
      star (shintaniVecU (q := q) true F r τ) *
        UnitIntervalFourier.coeff (fun x => classKernelOdd (q * q) r (zx y x) τ v) 1) :=
    fun r _ => ((h r).1).mul_left _
  refine ⟨(summable_sum hs).mul_left _, ?_⟩
  rw [pairingCoeffOdd_eq_theta _ _ y hy τ hG]
  simp_rw [(h _).2, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun r hr => (hs r hr)), ← tsum_mul_left]
  rfl

/-! ### The `T`-law of an odd Poisson term -/

lemma kernelPoissonTermOdd_translate (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (a c m : ℤ) :
    kernelPoissonTermOdd N r z (TernaryThetaCosetTranslation.translate τ) a c m =
      TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r *
        kernelPoissonTermOdd N r z τ a c (m - ((r.2.2.val : ℤ) + 4 * N * c)) := by
  have him : (TernaryThetaCosetTranslation.translate τ).im = τ.im := by
    simp [TernaryThetaCosetTranslation.translate]
  have hco : ((TernaryThetaCosetTranslation.translate τ : ℍ) : ℂ) = (τ : ℂ) + 1 := rfl
  unfold kernelPoissonTermOdd
  rw [kernelPoissonTerm_translate, him, hco]
  push_cast
  ring

lemma classTermOdd_translate (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ)
    (a : ℤ) :
    classTermOdd N r z (TernaryThetaCosetTranslation.translate τ) v a =
      TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r *
        classTermOdd N r z τ (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) a := by
  rw [vecMul_T]
  unfold classTermOdd
  by_cases h : (4 * (N : ℤ)) ∣ v 0 - (r.2.2.val : ℤ)
  · have h4 : (4 * (N : ℤ)) * ((v 0 - (r.2.2.val : ℤ)) / (4 * N)) = v 0 - (r.2.2.val : ℤ) :=
      Int.mul_ediv_cancel' h
    have hm : -(v 0 + v 1) = -v 1 - ((r.2.2.val : ℤ) + 4 * N * ((v 0 - (r.2.2.val : ℤ)) / (4 * N))) := by
      linarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h, ↓reduceIte]
    rw [kernelPoissonTermOdd_translate, hm]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h, ↓reduceIte, mul_zero]

lemma classKernelOdd_translate (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) :
    classKernelOdd N r z (TernaryThetaCosetTranslation.translate τ) v =
      TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r *
        classKernelOdd N r z τ (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) := by
  have him : (TernaryThetaCosetTranslation.translate τ).im = τ.im := by
    simp [TernaryThetaCosetTranslation.translate]
  unfold classKernelOdd
  simp_rw [classTermOdd_translate, tsum_mul_left, him]
  ring

/-- **L2 (odd `T`-law per class).** -/
theorem PclOdd_T (F : ℍ → ℂ) (y : ℝ) (hy : 0 < y) (v : Fin 2 → ℤ) (τ : ℍ) :
    PclOdd (q * q) (shintaniVecU true F) y v (ModularGroup.T • τ) =
      PclOdd (q * q) (shintaniVecU true F) y (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  have hT : ModularGroup.T • τ = TernaryThetaCosetTranslation.translate τ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_T_smul]
    simp [TernaryThetaCosetTranslation.translate, add_comm]
  have him : (TernaryThetaCosetTranslation.translate τ).im = τ.im := by
    simp [TernaryThetaCosetTranslation.translate]
  unfold PclOdd
  rw [hT]
  have hew : AffineCompactAdjoint.oddWeight (TernaryThetaCosetTranslation.translate τ) =
      AffineCompactAdjoint.oddWeight τ := by
    simp [AffineCompactAdjoint.oddWeight, him]
  rw [hew]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hG := shintaniVecU_T (q := q) true F r τ
  have hG' : shintaniVecU (q := q) true F r (TernaryThetaCosetTranslation.translate τ) =
      TernaryThetaRectangularVectorTranslation.tPhase _ _ r * shintaniVecU (q := q) true F r τ := hG
  rw [hG']
  simp_rw [classKernelOdd_translate]
  have hc : UnitIntervalFourier.coeff (fun x => TernaryThetaRectangularVectorTranslation.tPhase (width (q * q))
      (period (q * q)) r * classKernelOdd (q * q) r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ
        (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ))) 1 =
      TernaryThetaRectangularVectorTranslation.tPhase (width (q * q)) (period (q * q)) r *
        UnitIntervalFourier.coeff (fun x => classKernelOdd (q * q) r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ
        (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ))) 1 := by
    unfold UnitIntervalFourier.coeff
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x; ring
  rw [hc, star_mul']
  linear_combination (star (shintaniVecU (q := q) true F r τ) *
    UnitIntervalFourier.coeff (fun x => classKernelOdd (q * q) r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ
        (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ))) 1) * tPhase_norm (q * q) r

/-! ### Oddness in the residue: auxiliary lemmas for `PclOdd_neg` -/

theorem project_neg_fun {R : Type*} [Fintype R] (H : Subgroup (Equiv.Perm R)) (U : R → ℂ) (r : R) :
    FinitePermutationProjector.project H (fun s => -U s) r = -FinitePermutationProjector.project H U r := by
  simp [FinitePermutationProjector.project, Finset.sum_neg_distrib]

theorem oddKernel_normalized_neg (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (z τ : ℍ) :
    TernaryThetaRectangularVectorKernel.normalized M N (-r) z τ =
      -TernaryThetaRectangularVectorKernel.normalized M N r z τ := by
  unfold TernaryThetaRectangularVectorKernel.normalized TernaryThetaRectangularVectorKernel.raw
  rw [← mul_neg, ← tsum_neg]
  congr 1
  have hz : TernaryThetaRectangularDiscriminant.residue M N
      (TernaryThetaRectangularCosetArithmetic.representative M N (-r) +
        TernaryThetaRectangularCosetArithmetic.representative M N r) = 0 := by
    rw [map_add, TernaryThetaRectangularCosetArithmetic.residue_representative,
      TernaryThetaRectangularCosetArithmetic.residue_representative, neg_add_cancel]
  obtain ⟨u, hu⟩ := (TernaryThetaRectangularDiscriminant.residue_zero_iff M N _).1 hz
  have hrep : TernaryThetaRectangularCosetArithmetic.representative M N (-r) =
      TernaryThetaRectangularDiscriminant.scale M N u -
        TernaryThetaRectangularCosetArithmetic.representative M N r := by
    rw [hu]; abel
  let e : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) :=
    ⟨fun w => -u - w, fun w => -u - w, fun w => by simp, fun w => by simp⟩
  rw [← e.tsum_eq (TernaryThetaRectangularVectorKernel.term M N (-r) z τ)]
  refine tsum_congr fun w => ?_
  have hp : TernaryThetaRectangularVectorKernel.point M N (-r) (e w) =
      -TernaryThetaRectangularVectorKernel.point M N r w := by
    have : TernaryThetaRectangularCosetArithmetic.representative M N (-r) +
        TernaryThetaRectangularDiscriminant.scale M N (e w) =
        -(TernaryThetaRectangularCosetArithmetic.representative M N r +
          TernaryThetaRectangularDiscriminant.scale M N w) := by
      rw [hrep]; simp only [e, Equiv.coe_fn_mk, map_sub, map_neg]; abel
    unfold TernaryThetaRectangularVectorKernel.point
    rw [this]
    funext i
    simp [TernaryThetaRectangularVectorKernel.realParameter, TernaryThetaRectangularDual.parameter]
    fin_cases i <;> simp <;> ring
  unfold TernaryThetaRectangularVectorKernel.term
  rw [hp, TernaryThetaOddSchwartz.test_neg]

theorem shintaniVecU_neg_odd (F : ℍ → ℂ) (r : VecIndex q) (τ : ℍ) :
    shintaniVecU (q := q) true F (-r) τ = -shintaniVecU (q := q) true F r τ := by
  have hk : ∀ (r : VecIndex q) (z : ℍ), TernaryThetaAffineProjectedKernels.odd (q * q) (-r) z τ =
      -TernaryThetaAffineProjectedKernels.odd (q * q) r z τ := by
    intro r z
    unfold TernaryThetaAffineProjectedKernels.odd TernaryThetaAffineSourceSpace.project
    have key := project_comp_perm (TernaryThetaAffineSourceSpace.image (q * q)) (negPerm (q * q))
      (negPerm_commute_image (q * q))
      (fun s => TernaryThetaRectangularVectorKernel.normalized (width (q * q)) (period (q * q)) s
        (TernaryThetaSelectedDilation.halfSource z) τ) r
    have e : (fun s => TernaryThetaRectangularVectorKernel.normalized (width (q * q)) (period (q * q))
        (negPerm (q * q) s) (TernaryThetaSelectedDilation.halfSource z) τ) =
        fun s => -TernaryThetaRectangularVectorKernel.normalized (width (q * q)) (period (q * q)) s
          (TernaryThetaSelectedDilation.halfSource z) τ :=
      funext fun s => oddKernel_normalized_neg _ _ _ _ _
    rw [e] at key
    exact key.symm.trans (project_neg_fun _ _ _)
  have hv : ∀ s, shintaniVec (q := q) true F (-s) τ = -shintaniVec (q := q) true F s τ := by
    intro s
    simp only [shintaniVec, TernaryThetaAffineProjectedLifts.odd, hk, mul_neg,
      MeasureTheory.integral_neg]
  unfold shintaniVecU projectU
  have key := project_comp_perm (imageU (q * q)) (negPerm (q * q)) (negPerm_commute_imageU (q * q))
    (fun s => shintaniVec (q := q) true F s τ) r
  have e : (fun s => shintaniVec (q := q) true F (negPerm (q * q) s) τ) =
      fun s => -shintaniVec (q := q) true F s τ := funext fun s => hv s
  rw [e] at key
  exact key.symm.trans (project_neg_fun _ _ _)

theorem kernelPoissonTermOdd_neg (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (a c m : ℤ)
    (k0 k1 k2 : ℤ) (h0 : ((-s.1).val : ℤ) = (2 * (width N) ^ 2 : ℕ) * k0 - s.1.val)
    (h1 : ((-s.2.1).val : ℤ) = (period N : ℕ) * k1 - s.2.1.val)
    (h2 : ((-s.2.2).val : ℤ) = (period N : ℕ) * k2 - s.2.2.val) :
    kernelPoissonTermOdd N (-s) z τ (-a - k0) (-c - k2) (-m) = -kernelPoissonTermOdd N s z τ a c m := by
  have c2 : (((-s.2.2).val : ℕ) : ℂ) = 4 * N * k2 - s.2.2.val := by
    have := congrArg (Int.cast : ℤ → ℂ) h2; simp [period] at this ⊢; linear_combination this
  have hCC : (((-s.2.2).val : ℕ) : ℂ) / 2 + 2 * N * ((-c - k2 : ℤ) : ℂ) =
      -((s.2.2.val : ℂ) / 2 + 2 * N * (c : ℂ)) := by
    rw [c2]; push_cast; ring
  unfold kernelPoissonTermOdd
  rw [kernelPoissonTerm_neg N s z τ a c m k0 k1 k2 h0 h1 h2]
  simp only [Prod.snd_neg]
  rw [hCC]
  push_cast
  ring

theorem classKernelOdd_neg (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ)
    (v : Fin 2 → ℤ) : classKernelOdd N (-r) z τ (-v) = -classKernelOdd N r z τ v := by
  unfold classKernelOdd
  rw [← mul_neg, ← tsum_neg]
  congr 1
  obtain ⟨k0, h0⟩ := exists_neg_val (2 * (width N) ^ 2) r.1
  obtain ⟨k1, h1⟩ := exists_neg_val (period N) r.2.1
  obtain ⟨k2, h2⟩ := exists_neg_val (period N) r.2.2
  let e : ℤ ≃ ℤ := ⟨fun a => -a - k0, fun a => -a - k0, fun a => by simp, fun a => by simp⟩
  rw [← e.tsum_eq (classTermOdd N (-r) z τ (-v))]
  refine tsum_congr fun a => ?_
  have hp : ((period N : ℕ) : ℤ) = 4 * N := by simp [period]
  unfold classTermOdd
  by_cases hd : (4 * (N : ℤ)) ∣ v 0 - (r.2.2.val : ℤ)
  · obtain ⟨c, hc⟩ := id hd
    have hd' : (4 * (N : ℤ)) ∣ (-v) 0 - (((-r).2.2.val : ℕ) : ℤ) := by
      simp only [Prod.snd_neg, Pi.neg_apply]
      rw [h2, hp]
      exact ⟨-c - k2, by linarith⟩
    rw [if_pos hd, if_pos hd']
    have hN : (4 * (N : ℤ)) ≠ 0 := by have := NeZero.ne N; positivity
    have e1 : (v 0 - (r.2.2.val : ℤ)) / (4 * N) = c := by rw [hc]; exact Int.mul_ediv_cancel_left _ hN
    have e2 : ((-v) 0 - (((-r).2.2.val : ℕ) : ℤ)) / (4 * N) = -c - k2 := by
      have : (-v) 0 - (((-r).2.2.val : ℕ) : ℤ) = 4 * N * (-c - k2) := by
        simp only [Prod.snd_neg, Pi.neg_apply]
        rw [h2, hp]; linarith
      rw [this]; exact Int.mul_ediv_cancel_left _ hN
    rw [e1, e2]
    exact kernelPoissonTermOdd_neg N r z τ a c (-(v 1)) k0 k1 k2 h0 h1 h2
  · have hd' : ¬ (4 * (N : ℤ)) ∣ (-v) 0 - (((-r).2.2.val : ℕ) : ℤ) := by
      intro h
      apply hd
      simp only [Prod.snd_neg, Pi.neg_apply] at h
      rw [h2, hp] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨-c - k2, by linarith⟩
    rw [if_neg hd, if_neg hd']
    simp

theorem integrableOn_classKernelOdd (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y)
    (τ : ℍ) (v : Fin 2 → ℤ) : IntegrableOn (fun x : ℝ => classKernelOdd N s (zx y x) τ v) (Ico 0 1) := by
  obtain ⟨M, hM, hb⟩ := exists_classTermOdd_bound N s y hy τ
  have hMa : ∀ v, Summable (fun a => M (v, a)) := fun v => hM.prod_factor v
  have : ContinuousOn (fun x : ℝ => classKernelOdd N s (zx y x) τ v) (Icc 0 1) := by
    unfold classKernelOdd
    simp_rw [zx_im hy]
    refine continuousOn_const.mul ?_
    exact continuousOn_tsum (u := fun a => M (v, a))
      (fun a => (continuous_classTermOdd N s y hy τ v a).continuousOn) (hMa v) (fun a x hx => hb v a x hx)
  exact this.integrableOn_Icc.mono_set Ico_subset_Icc_self

/-- The odd class kernel is the even one times `i y (v₀ σ + v₁)/2`. -/
theorem classKernelOdd_eq (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z σ : ℍ) (v : Fin 2 → ℤ) :
    classKernelOdd N r z σ v =
      Complex.I * (z.im : ℂ) * ((v 0 : ℂ) / 2 * (σ : ℂ) + (v 1 : ℂ) / 2) * classKernel N r z σ v := by
  by_cases hd : (4 * (N : ℤ)) ∣ v 0 - (r.2.2.val : ℤ)
  · have hC := classC_cast N r.2.2.val (v 0) hd
    have hv : (σ.im : ℂ) ≠ 0 := by exact_mod_cast σ.im_pos.ne'
    have hterm : ∀ a, classTermOdd N r z σ v a =
        (Complex.I * ((v 0 : ℂ) / 2 * (σ : ℂ) + (v 1 : ℂ) / 2) * ((z.im / σ.im : ℝ) : ℂ)) *
          classTerm N r z σ v a := by
      intro a
      simp only [classTermOdd, classTerm, if_pos hd, kernelPoissonTermOdd, hC]
      push_cast
      ring_nf
    unfold classKernelOdd classKernel
    simp_rw [hterm]
    rw [tsum_mul_left]
    push_cast
    field_simp
  · have h1 : classKernelOdd N r z σ v = 0 := by
      simp only [classKernelOdd, classTermOdd, if_neg hd, tsum_zero, mul_zero]
    rw [h1, classKernel_eq_zero_of_not_dvd N r z σ v hd]; simp

/-- The vector (odd) `S`-factor is `−1/τ` times the even one. -/
theorem vecSFactor_eq (N : ℕ) [NeZero N] (τ : ℍ) :
    TernaryThetaRectangularVectorPoisson.normalizedSFactor (width N) (period N) τ =
      -(TernaryThetaRectangularEvenPoisson.normalizedSFactor (width N) (period N) τ / (τ : ℂ)) := by
  unfold TernaryThetaRectangularVectorPoisson.normalizedSFactor TernaryThetaRectangularEvenPoisson.normalizedSFactor
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hv := τ.im_pos
  have hv' := (TernaryThetaFourierInversion.inverted τ).im_pos
  have h32 : ∀ x : ℝ, 0 < x → ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) = (x : ℂ) * (Real.sqrt x : ℂ) := by
    intro x hx
    rw [rpow_three_halves_eq x hx]; push_cast; rfl
  rw [h32 _ hv, h32 _ hv']
  have hsq : (Real.sqrt τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv).ne'
  have hvC : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hc : star (TernaryThetaFourierInversion.inverted τ : ℂ) = -(starRingEnd ℂ (τ : ℂ))⁻¹ := by
    rw [Complex.star_def, TernaryThetaFourierInversion.inverted_coe]; simp
  have hcτ : starRingEnd ℂ (τ : ℂ) ≠ 0 := by simpa using hτ
  have hn : (((TernaryThetaFourierInversion.inverted τ).im : ℝ) : ℂ) =
      (τ.im : ℂ) / ((τ : ℂ) * starRingEnd ℂ (τ : ℂ)) := by
    rw [POS.Equiv.im_inverted]
    push_cast
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hc, hn]
  have hA : (((width N : ℕ) : ℂ) * ((period N : ℕ) : ℂ)) ≠ 0 := by
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp only [width, period]; push_cast; simp [hNC]
  field_simp

/-- **`S`-law of an odd Poisson class** (odd analogue of `classKernel_inverted`; Poisson summation in the `A`-variable
with the polynomial factor `(Cτ − m/2)`, which transforms to `(vS)`-factor `/τ`).  The overall sign `−1` is forced by
`Knorm_{-s} = −Knorm_s`: summing over `v` must reproduce `Knorm_r(−1/τ) = sF Σ_s sPhase r s Knorm_s(τ)`. -/
theorem classKernelOdd_inverted (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) :
    classKernelOdd N r z (TernaryThetaFourierInversion.inverted τ) v =
      -(TernaryThetaRectangularVectorPoisson.normalizedSFactor (width N) (period N) τ *
        ∑ s : Residues (width N) (period N),
          star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r s) *
            classKernelOdd N s z τ ![v 1, -v 0]) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [classKernelOdd_eq, classKernel_inverted, vecSFactor_eq]
  simp_rw [classKernelOdd_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  set c : ℂ := Complex.I * (z.im : ℂ) * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) with hc
  have hs : ∑ s : Residues (width N) (period N),
      star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r s) *
        (c * classKernel N s z τ ![v 1, -v 0]) =
      c * ∑ s : Residues (width N) (period N),
      star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r s) *
        classKernel N s z τ ![v 1, -v 0] := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs, TernaryThetaFourierInversion.inverted_coe, hc]
  push_cast
  field_simp
  ring

/-- **L3 (odd `S`-law per class).**  As `Pcl_S`, with the odd weight `v^{-1/2}` and the odd `S`-multiplier. -/
theorem PclOdd_S {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (y : ℝ) (hy : 0 < y) (v : Fin 2 → ℤ) (τ : ℍ) :
    PclOdd (q * q) (shintaniVecU true F) y v (ModularGroup.S • τ) =
      PclOdd (q * q) (shintaniVecU true F) y (v ᵥ* (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  set N := q * q with hN
  set sF := TernaryThetaRectangularVectorPoisson.normalizedSFactor (width N) (period N) τ with hsF
  have hvS : v ᵥ* (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) = ![v 1, -v 0] := by
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.S]
  rw [hvS, ← TernaryThetaFourierInversion.inverted_eq_S]
  have hcont := hF.1.continuous
  have hd := hF.1.2.2.1
  set G : Residues (width N) (period N) → ℂ := fun s => shintaniVecU (q := q) true F s τ with hG
  have hGS : ∀ r, shintaniVecU (q := q) true F r (TernaryThetaFourierInversion.inverted τ) =
      sF * TernaryThetaRectangularVectorIsometry.transform (width N) (period N) G r := fun r =>
    shintaniVecU_S true hcont hd r τ
  set c : Residues (width N) (period N) → ℂ := fun s =>
    UnitIntervalFourier.coeff (fun x => classKernelOdd N s (zx y x) τ ![v 1, -v 0]) 1 with hc
  have hcoef : ∀ r, UnitIntervalFourier.coeff
      (fun x => classKernelOdd N r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) (TernaryThetaFourierInversion.inverted τ) v) 1 =
      -(sF * ∑ t, star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t) * c t) := by
    intro r
    have h1 : (fun x => classKernelOdd N r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) (TernaryThetaFourierInversion.inverted τ) v) =
        fun x => (-sF) * ∑ t, star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t) *
          classKernelOdd N t (zx y x) τ ![v 1, -v 0] := funext fun x => by
      rw [classKernelOdd_inverted N r (zx y x) τ v]; ring
    rw [h1]
    have := coeff_fsum (Finset.univ : Finset (Residues (width N) (period N)))
      (fun t => star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t))
      (fun t x => classKernelOdd N t (zx y x) τ ![v 1, -v 0])
      (fun t => integrableOn_classKernelOdd N t y hy τ _) 1
    rw [coeff_const_mul', this]
    ring
  have hsc : (AffineCompactAdjoint.oddWeight (TernaryThetaFourierInversion.inverted τ) : ℂ) *
      (star sF * sF * (2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2)) =
      (AffineCompactAdjoint.oddWeight τ : ℂ) := by
    have h := POS.Equiv.weight_inverted_mul_complex (N := N) true τ
    have hw : ∀ t : ℍ, (RapidPeterssonPairing.weight true t) = AffineCompactAdjoint.oddWeight t := fun t => by
      simp [RapidPeterssonPairing.weight, AffineCompactAdjoint.oddWeight]
    simp only [hw] at h
    have hs : POS.Equiv.sFactor N true τ = sF := rfl
    rw [hs] at h
    rw [← h]; ring
  have hGodd : ∀ s, G (-s) = -G s := fun s => shintaniVecU_neg_odd F s τ
  unfold PclOdd
  have key : ∑ r, star (shintaniVecU (q := q) true F r (TernaryThetaFourierInversion.inverted τ)) *
      UnitIntervalFourier.coeff
        (fun x => classKernelOdd N r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) (TernaryThetaFourierInversion.inverted τ) v) 1 =
      (star sF * sF) * ((2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2) * ∑ s, star (G s) * c s) := by
    calc _ = ∑ r, star (sF * TernaryThetaRectangularVectorIsometry.transform (width N) (period N) G r) *
          (-(sF * ∑ t, star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t) * c t)) :=
          Finset.sum_congr rfl (fun r _ => by rw [hGS r, hcoef r])
      _ = -((star sF * sF) * ∑ r, star (TernaryThetaRectangularVectorIsometry.transform (width N) (period N) G r) *
          (∑ t, star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t) * c t)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [star_mul']; ring
      _ = _ := by
          rw [sum_star_transform_mul]
          have : ∑ s, star (G s) * c (-s) = -∑ s, star (G s) * c s := by
            rw [← Finset.sum_neg_distrib]
            exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun s => by simp [hGodd])
          rw [this]; ring
  rw [key, ← hsc]
  ring

/-- **L7 (odd evenness of classes).**  `PclOdd (−v) = PclOdd v`: the term `(r,a,c,m) ↦ (−r,−a,−c,−m)` flips the sign of
`κ = Cτ − m/2`, and `G(−r) = −G(r)` for the odd lift. -/
theorem PclOdd_neg (F : ℍ → ℂ) (y : ℝ) (hy : 0 < y) (v : Fin 2 → ℤ) (τ : ℍ) :
    PclOdd (q * q) (shintaniVecU true F) y (-v) τ = PclOdd (q * q) (shintaniVecU true F) y v τ := by
  unfold PclOdd
  rw [← Equiv.sum_comp (Equiv.neg (Residues (width (q * q)) (period (q * q))))]
  have : ∀ r : Residues (width (q * q)) (period (q * q)),
      star (shintaniVecU (q := q) true F (Equiv.neg _ r) τ) *
        UnitIntervalFourier.coeff
          (fun x => classKernelOdd (q * q) (Equiv.neg _ r)
            (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ (-v)) 1 =
      star (shintaniVecU (q := q) true F r τ) *
        UnitIntervalFourier.coeff
          (fun x => classKernelOdd (q * q) r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ v) 1 := by
    intro r
    simp only [Equiv.neg_apply, shintaniVecU_neg_odd, classKernelOdd_neg]
    unfold UnitIntervalFourier.coeff
    simp [MeasureTheory.integral_neg]
  simp only [this]

lemma classTermOdd_zero_row_of_eq {N : ℕ} [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (n : ℕ) (a : ℤ)
    (h : r.2.2 = 0) :
    classTermOdd N r z τ ![0, (n : ℤ)] a = kernelPoissonTermOdd N r z τ a 0 (-(n : ℤ)) := by
  simp [classTermOdd, h]

lemma classTermOdd_zero_row_of_ne {N : ℕ} [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (n : ℕ) (a : ℤ)
    (h : r.2.2 ≠ 0) : classTermOdd N r z τ ![0, (n : ℤ)] a = 0 := by
  unfold classTermOdd
  rw [if_neg]
  intro hd
  have hlt : r.2.2.val < 4 * N := ZMod.val_lt r.2.2
  have hpos : 0 < r.2.2.val := Nat.pos_of_ne_zero (fun h0 => h ((ZMod.val_eq_zero _).mp h0))
  have hd' : (4 * (N : ℤ)) ∣ (r.2.2.val : ℤ) := by simpa using hd
  have := Int.le_of_dvd (by exact_mod_cast hpos) hd'
  have h2 : (r.2.2.val : ℤ) < 4 * N := by exact_mod_cast hlt
  omega

/-- On the class `(0,n)` the odd kernel is the even one times the `x`-independent factor `i n y / 2`. -/
lemma classKernelOdd_zero_class (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) {y : ℝ} (hy : 0 < y)
    (x : ℝ) (τ : ℍ) (n : ℕ) :
    classKernelOdd N r (zx y x) τ ![0, (n : ℤ)] =
      (Complex.I * (n : ℂ) * (y : ℂ) / 2) * classKernel N r (zx y x) τ ![0, (n : ℤ)] := by
  have hτ : (τ.im : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
  by_cases h : r.2.2 = 0
  · unfold classKernelOdd classKernel
    simp_rw [classTermOdd_zero_row_of_eq r _ τ n _ h, classTerm_zero_row_of_eq r _ τ n _ h]
    simp only [kernelPoissonTermOdd, h, ZMod.val_zero, Nat.cast_zero, zero_div, zero_add, mul_zero, zero_mul,
      zx_im hy]
    simp only [tsum_mul_left]
    push_cast
    field_simp
    ring
  · unfold classKernelOdd classKernel
    simp [classTermOdd_zero_row_of_ne r _ τ n _ h, classTerm_zero_row_of_ne r _ τ n _ h]

/-- **Frequency selection (odd leaf).**  Odd analogue of `Pcl_zero_class_select`. -/
theorem PclOdd_zero_class_select (F : ℍ → ℂ) (y : ℝ) (hy : 0 < y) (n : ℕ) (τ : ℍ) :
    PclOdd (q * q) (shintaniVecU true F) y ![0, (n : ℤ)] τ =
      (AffineCompactAdjoint.oddWeight τ : ℂ) * ∑ r, star (shintaniVecU (q := q) true F r τ) *
        (((y * τ.im / 2 : ℝ) : ℂ) * ∑' a : ℤ,
          if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)) + 2 * ((q * q : ℕ) : ℝ) * a) = 1 then
            classTermOdd (q * q) r (zx y 0) τ ![0, (n : ℤ)] a else 0) := by
  have hτ : (τ.im : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
  have hcont : ∀ r : Residues (width (q * q)) (period (q * q)),
      Continuous (fun x : ℝ => classKernel (q * q) r (zx y x) τ ![0, (n : ℤ)]) := fun r =>
    continuous_classKernel_zx _ r y hy τ _
  have hL : PclOdd (q * q) (shintaniVecU true F) y ![0, (n : ℤ)] τ =
      (AffineCompactAdjoint.oddWeight τ : ℂ) * ((Complex.I * (n : ℂ) * (y : ℂ) / 2) *
        ∑ r, star (shintaniVecU (q := q) true F r τ) *
          UnitIntervalFourier.coeff (fun x => classKernel (q * q) r (zx y x) τ ![0, (n : ℤ)]) 1) := by
    unfold PclOdd
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : (fun x => classKernelOdd (q * q) r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ ![0, (n : ℤ)]) =
        fun x => (Complex.I * (n : ℂ) * (y : ℂ) / 2) * classKernel (q * q) r (zx y x) τ ![0, (n : ℤ)] :=
      funext fun x => classKernelOdd_zero_class _ r hy x τ n
    rw [this, coeff_const_mul']
    ring
  rw [hL, sel_core (q * q) (fun r => shintaniVecU (q := q) true F r τ) (projectU_mem (q * q) _) hy τ n]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hT : ∀ a, classTermOdd (q * q) r (zx y 0) τ ![0, (n : ℤ)] a =
      (Complex.I * (n : ℂ) * (y : ℂ) / (2 * τ.im)) * classTerm (q * q) r (zx y 0) τ ![0, (n : ℤ)] a := by
    intro a
    by_cases h : r.2.2 = 0
    · rw [classTermOdd_zero_row_of_eq r _ τ n _ h, classTerm_zero_row_of_eq r _ τ n _ h]
      simp only [kernelPoissonTermOdd, h, ZMod.val_zero, Nat.cast_zero, zero_div, zero_add, mul_zero, zero_mul,
        zx_im hy]
      push_cast
      field_simp
      ring
    · rw [classTermOdd_zero_row_of_ne r _ τ n _ h, classTerm_zero_row_of_ne r _ τ n _ h, mul_zero]
  have : (∑' a : ℤ, if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)) + 2 * ((q * q : ℕ) : ℝ) * a) = 1 then
            classTermOdd (q * q) r (zx y 0) τ ![0, (n : ℤ)] a else 0) =
      (Complex.I * (n : ℂ) * (y : ℂ) / (2 * τ.im)) * ∑' a : ℤ,
        if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)) + 2 * ((q * q : ℕ) : ℝ) * a) = 1 then
          classTerm (q * q) r (zx y 0) τ ![0, (n : ℤ)] a else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun a => ?_
    split_ifs
    · exact hT a
    · simp
  rw [this]
  push_cast
  field_simp

lemma sum_zero_row_zero_odd {N : ℕ} [NeZero N] {n : ℕ} (hn0 : 0 < n) (r : Residues (width N) (period N)) (z τ : ℍ)
    (hr : ¬ (n ∣ 4 * N ∧ r.2.2 = 0 ∧ r.1 = -((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)))) :
    ∑' a : ℤ, (if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * (N : ℝ)) + 2 * (N : ℝ) * a) = 1 then
      classTermOdd N r z τ ![0, (n : ℤ)] a else 0) = 0 := by
  refine (tsum_congr fun a => ?_).trans tsum_zero
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := sel_cond hn0 r.1 a h
    by_cases h4 : r.2.2 = 0
    · exact absurd ⟨h1, h4, h3⟩ hr
    · exact classTermOdd_zero_row_of_ne r z τ n a h4
  · rfl

lemma sum_zero_row_val_odd {N : ℕ} [NeZero N] {n : ℕ} (hn : n ∣ 4 * N) (hn0 : 0 < n) (j : ZMod (period N))
    (z τ : ℍ) :
    ∑' a : ℤ, (if (-(n : ℝ)) * (((((-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)), j, 0) :
        Residues (width N) (period N)).1.val : ℕ) : ℝ) / (4 * (N : ℝ)) + 2 * (N : ℝ) * a) = 1 then
      classTermOdd N (-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)), j, 0) z τ ![0, (n : ℤ)] a else 0) =
      kernelPoissonTermOdd N (-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)), j, 0) z τ (-1) 0 (-(n : ℤ)) := by
  rw [tsum_eq_single (-1)]
  · rw [if_pos (sel_cond_true hn hn0)]
    exact classTermOdd_zero_row_of_eq _ z τ n _ rfl
  · intro a ha
    rw [if_neg]
    intro h
    exact ha (sel_cond hn0 _ a h).2.1

/-- **L5 (odd zero modes).**  Class `0` vanishes; class `(0,n)` is `¼ Σ_j zeroModeTermOdd n j`
for `n ∣ 4N`, and `0` otherwise. -/
theorem PclOdd_zero_mode :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {F : ℍ → ℂ}, POS.IsRegTest q F → ∀ y : ℝ, 0 < y →
    (∀ τ : ℍ, PclOdd (q * q) (shintaniVecU true F) y 0 τ = 0) ∧
    ∀ (n : ℕ) (τ : ℍ), 0 < n →
      PclOdd (q * q) (shintaniVecU true F) y ![0, (n : ℤ)] τ =
        if n ∣ 4 * (q * q) then
          (c₁ : ℂ) * ∑ j : ZMod (period (q * q)),
            zeroModeTermOdd (q * q) (shintaniVecU true F) y n j τ.re τ.im
        else 0 := by
  have hN' : 0 < q * q := Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨1 / 4, by norm_num, fun {F} _ y hy => ⟨fun τ => ?_, fun n τ hn0 => ?_⟩⟩
  · have h0 : (0 : Fin 2 → ℤ) = ![0, ((0 : ℕ) : ℤ)] := by ext i; fin_cases i <;> simp
    rw [h0, PclOdd_zero_class_select F y hy 0 τ]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    refine (tsum_congr fun a => ?_).trans tsum_zero
    rw [if_neg]; simp
  · rw [PclOdd_zero_class_select F y hy n τ]
    split_ifs with hn
    · set G := shintaniVecU (q := q) true F with hG
      have hι : Function.Injective (fun j : ZMod (period (q * q)) =>
          ((-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), j, 0) :
            Residues (width (q * q)) (period (q * q)))) := by
        intro j j' h
        simpa using congrArg (fun r => r.2.1) h
      have hsum : ∑ r : Residues (width (q * q)) (period (q * q)), star (G r τ) *
          (((y * τ.im / 2 : ℝ) : ℂ) * ∑' a : ℤ,
            if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)) + 2 * ((q * q : ℕ) : ℝ) * a) = 1 then
              classTermOdd (q * q) r (zx y 0) τ ![0, (n : ℤ)] a else 0) =
          ∑ j : ZMod (period (q * q)), star (G (-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), j, 0) τ) *
            (((y * τ.im / 2 : ℝ) : ℂ) * kernelPoissonTermOdd (q * q)
              (-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), j, 0) (zx y 0) τ (-1) 0 (-(n : ℤ))) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun j : ZMod (period (q * q)) =>
            ((-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), j, 0) :
              Residues (width (q * q)) (period (q * q)))))) ?_,
          Finset.sum_image (fun a _ b _ h => hι h)]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_zero_row_val_odd hn hn0]
        · intro r _ hr
          rw [sum_zero_row_zero_odd hn0 r (zx y 0) τ, mul_zero, mul_zero]
          rintro ⟨-, h2, h3⟩
          apply hr
          rw [Finset.mem_image]
          refine ⟨r.2.1, Finset.mem_univ _, ?_⟩
          ext <;> simp [h2, h3]
      rw [hsum, Finset.mul_sum, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.neg (ZMod (period (q * q)))) _ _ (fun x => ?_)
      have hfam : firstFamily (q * q) n (-x) = -((-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), x, 0) :
          Residues (width (q * q)) (period (q * q))) := by
        simp [firstFamily]
      have hτ : (⟨τ.re, τ.im⟩ : ℂ) = (τ : ℂ) := Complex.ext rfl rfl
      have hkp : kernelPoissonTermOdd (q * q)
          (-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), x, 0) (zx y 0) τ (-1) 0 (-(n : ℤ)) =
          (Complex.I * ((n : ℂ) / 2) * ((y / τ.im : ℝ) : ℂ)) *
            kernelPoissonTerm (q * q)
              (-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), x, 0) (zx y 0) τ (-1) 0 (-(n : ℤ)) := by
        unfold kernelPoissonTermOdd
        rw [zx_im hy]
        simp
        ring
      simp only [Equiv.neg_apply]
      rw [hkp, kpt_zero_mode hn hn0 x hy τ]
      unfold zeroModeTermOdd
      have hneg := shintaniVecU_neg_odd (q := q) F
        ((-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), x, 0)) τ
      rw [hfam, hτ, UpperHalfPlane.ofComplex_apply, hG, hneg, ← e_neg_val_neg n (-x), neg_neg]
      simp only [AffineCompactAdjoint.oddWeight, star_neg]
      have hv : (Real.sqrt τ.im : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr τ.im_pos).ne'
      have hτi : (τ.im : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
      have hsq : (τ.im : ℂ) = (Real.sqrt τ.im : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt τ.im_pos.le]
      push_cast
      rw [hsq] at hτi ⊢
      field_simp
      ring
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
      rw [sum_zero_row_zero_odd hn0 r (zx y 0) τ (fun h => hn h.1)]
      simp

/-! ### `pairingCoeffOdd_orbit` from the leaves -/

/-- **O1a-ii′ (pairingCoeffOdd_orbit).**  The odd orbit-decomposition identity (odd analogue of `pairingCoeff_orbit`),
with an absolute constant `c₀ > 0`.  Proved from the odd L1, L2, L3, L5, L7 and `lattice_unfold_vec`, `law_SL2Z_pair`. -/
theorem pairingCoeffOdd_orbit :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {F : ℍ → ℂ}, POS.IsRegTest q F → ∀ y : ℝ, 0 < y → ∀ τ : ℍ,
      pairingCoeffOdd (q * q) (shintaniVecU true F) y τ =
      (c₀ : ℂ) * orbitSumInf (fun τ' : ℍ => zeroModePOdd (q * q) (shintaniVecU true F) y τ'.re τ'.im) τ := by
  obtain ⟨c₁, hc₁, hzm⟩ := PclOdd_zero_mode (q := q)
  refine ⟨2 * c₁, by positivity, fun {F} hF y hy τ => ?_⟩
  set G := shintaniVecU (q := q) true F with hG
  set f : (Fin 2 → ℤ) → ℍ → ℂ := fun v τ => PclOdd (q * q) G y v τ with hf
  have hcov : ∀ (γ : SL(2, ℤ)) (v : Fin 2 → ℤ) (τ : ℍ),
      f v (γ • τ) = f (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ :=
    fun γ => law_SL2Z_pair (P := f) (fun v τ => PclOdd_S hF y hy v τ)
      (fun v τ => PclOdd_T (q := q) F y hy v τ) γ
  have hsum : ∀ τ, Summable fun v => ‖f v τ‖ :=
    fun τ => (pairingCoeffOdd_eq_tsum (q := q) F y hy τ).1.norm
  obtain ⟨hsumc, hunf⟩ := lattice_unfold_vec f hcov (fun v τ => PclOdd_neg (q := q) F y hy v τ) hsum τ
  rw [(pairingCoeffOdd_eq_tsum (q := q) F y hy τ).2]
  obtain ⟨h0, hn⟩ := hzm hF y hy
  set Z : ℕ → ℍ → ℂ := fun n τ' => ∑ j : ZMod (period (q * q)),
    zeroModeTermOdd (q * q) G y n j τ'.re τ'.im with hZ
  set g : ℕ → ℍ → ℂ := fun n τ' => if n ∣ 4 * (q * q) then (c₁ : ℂ) * Z n τ' else 0 with hg
  have hfg : ∀ n : ℕ, f ![0, (n : ℤ) + 1] = g (n + 1) := by
    intro n; funext τ'
    have := hn (n + 1) τ' (Nat.succ_pos n)
    simpa [hf, hg, hZ] using this
  have hsumZ : ∀ n ∈ (4 * (q * q)).divisors,
      Summable fun c : HyperbolicQuotient.EffectiveModular ⧸ infStab => Z n ((Quotient.out c)⁻¹ • τ) := by
    intro n hn'
    have hdvd : n ∣ 4 * (q * q) := Nat.dvd_of_mem_divisors hn'
    have hpos : 0 < n := Nat.pos_of_mem_divisors hn'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := hsumc k
    simp only [hfg k, hg, if_pos hdvd] at this
    have h2 := this.mul_left (1 / (c₁ : ℂ))
    have hc : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁.ne'
    refine h2.congr fun c => ?_
    field_simp
  have horb : ∀ n : ℕ, orbitSumInf (g n) τ =
      if n ∣ 4 * (q * q) then (c₁ : ℂ) * orbitSumInf (Z n) τ else 0 := by
    intro n
    unfold orbitSumInf
    by_cases h : n ∣ 4 * (q * q)
    · simp only [hg, if_pos h]; exact tsum_mul_left
    · simp [hg, h]
  have hzP : orbitSumInf (fun τ' : ℍ => zeroModePOdd (q * q) G y τ'.re τ'.im) τ =
      ∑ n ∈ (4 * (q * q)).divisors, orbitSumInf (Z n) τ := by
    unfold orbitSumInf
    have : ∀ c : HyperbolicQuotient.EffectiveModular ⧸ infStab,
        zeroModePOdd (q * q) G y ((Quotient.out c)⁻¹ • τ).re ((Quotient.out c)⁻¹ • τ).im =
          ∑ n ∈ (4 * (q * q)).divisors, Z n ((Quotient.out c)⁻¹ • τ) := fun c => rfl
    simp_rw [this]
    exact Summable.tsum_finsetSum hsumZ
  rw [hunf, hzP, show f 0 τ = 0 from h0 τ, zero_add]
  simp_rw [hfg]
  have hshift : ∑' n : ℕ, orbitSumInf (g (n + 1)) τ =
      ∑ n ∈ (4 * (q * q)).divisors, (c₁ : ℂ) * orbitSumInf (Z n) τ := by
    set h : ℕ → ℂ := fun n => orbitSumInf (g n) τ with hh
    have hsupp : ∀ n ∉ (4 * (q * q)).divisors, h n = 0 := by
      intro n hnd
      have : ¬ n ∣ 4 * (q * q) := fun hd =>
        hnd (Nat.mem_divisors.mpr ⟨hd, by have := NeZero.pos q; positivity⟩)
      simp [hh, horb, this]
    have h0' : h 0 = 0 := hsupp 0 (by simp)
    have hsm : Summable h := summable_of_ne_finset_zero hsupp
    have e2 : ∑ n ∈ (4 * (q * q)).divisors, h n = h 0 + ∑' n : ℕ, h (n + 1) := by
      have e0 : ∑' n, h n = ∑ n ∈ (4 * (q * q)).divisors, h n := tsum_eq_sum hsupp
      rw [← e0]; exact hsm.tsum_eq_zero_add
    rw [h0', zero_add] at e2
    change ∑' n : ℕ, h (n + 1) = _
    rw [← e2]
    refine Finset.sum_congr rfl fun n hn' => ?_
    show orbitSumInf (g n) τ = _
    rw [horb, if_pos (Nat.dvd_of_mem_divisors hn')]
  rw [hshift, ← Finset.mul_sum]
  push_cast
  ring

end DirichletWeylBound.POS.Unit.Xi
