module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoercivity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryGaussianLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Whittaker
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.WhittakerODE
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.WhittakerMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.WhittakerPos
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.WhittakerOdd
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Shim1Strip
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.PolyBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineVectorInverse
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.XiOdeSpec
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.XiOdeOdd
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Shim1Growth

set_option maxSynthPendingDepth 3

/-!
# (base part) POS-Ξ S: SHIM1 for the vector kernel with the corrected coset family (BLUEPRINT-POS-R7.md §1; notes/POS-SHIM1.md §1–§4, §7)

`shim1_vec`: the first `z`-Fourier coefficient of `M_U F = θ(projectU θ*F)` is `parityUnit · κ · profile · conj(Ξ(g, v))`.

Leaves (each 1–5 h):
* **S1** `kernel_poisson`: Poisson summation in `B` for the theta kernel of a coset (POS-SHIM1 §1, item 2);
* **S2** `zero_mode_freq_one`: the `x`-frequency-`1` coefficient of the `C = 0` terms is carried exactly by `s(n,j)` (§1, item 3);
* **S3** `shim1_unfolded`: Weil covariance of the `(C,k)` lattice + unfolding (§1 item 4, §2 item 5):
  `ĉ₁(y) = 2y ∫₀^∞ √v e^{−2πv} e^{−πy²/(4v)} conj(Ξ(g,v)) dv/v²` (even parity);
* **S4** `exists_whittaker`: a concrete Whittaker-type `W` with S4a (Whittaker form of `Ξ(g, ·)` since `θ*F` is a
  Δ-eigenfunction), S4b (Mellin identity, §3) and S4c (positivity at large `v`);
* **O1** `shim1_vec_odd`: the odd parity (R7 §4; exponent `oddExp = −2`, unit `−i`), *proved* from the sorried leaves
  **O1a** `shim1_unfolded_odd` and **O1b** `exists_whittaker_odd`.
(This file is the part of the former `Shim1Vec.lean` before `pairingCoeff_orbit`; split out so that `MixedModel.lean` can build on it.)
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open scoped Classical

variable {q : ℕ} [NeZero q]

/-- The even theta kernel of the coset `s` at `(z, τ)`: `√v Σ_{V ∈ s + R_V} e(Q(V)τ) e^{−πvδ_z(V)²}`, `v = Im τ`
(R7 §1; `cosetPt`, `quadForm`, `delta`). -/
def thetaKernel (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  ((Real.sqrt τ.im : ℝ) : ℂ) * ∑' w : Fin 3 → ℤ,
    Complex.exp (2 * Real.pi * Complex.I * (quadForm (cosetPt N s w) : ℂ) * (τ : ℂ)) *
      ((Real.exp (-Real.pi * τ.im * delta z (cosetPt N s w) ^ 2) : ℝ) : ℂ)

/-! ### Auxiliary lemmas for S1 -/

/-- Poisson summation for a complex-linear-phase Gaussian on the coset `β + 2ℤ`. -/
theorem gauss_poisson (γ : ℂ) {a : ℝ} (ha : 0 < a) (β S : ℝ) :
    ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * γ * ((β : ℂ) + 2 * n) - Real.pi * a * ((β : ℂ) + 2 * n - S) ^ 2) =
      ((1 / (2 * Real.sqrt a) : ℝ) : ℂ) * ∑' m : ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / 2 * β)) * Complex.exp (2 * Real.pi * Complex.I * (γ - (m : ℂ) / 2) * S) *
          Complex.exp (-Real.pi * (γ - (m : ℂ) / 2) ^ 2 / a) := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  set z0 : ℂ := 2 * γ + 2 * Complex.I * a * ((β : ℂ) - S) with hz0
  set τ0 : ℂ := 4 * Complex.I * a with hτ0
  set c0 : ℂ := 2 * Real.pi * Complex.I * γ * β - Real.pi * a * ((β : ℂ) - S) ^ 2 with hc0
  have h1 : ∀ n : ℤ, Complex.exp (2 * Real.pi * Complex.I * γ * ((β : ℂ) + 2 * n) -
      Real.pi * a * ((β : ℂ) + 2 * n - S) ^ 2) = Complex.exp c0 * jacobiTheta₂_term n z0 τ0 := by
    intro n
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    simp only [hz0, hτ0, hc0]
    linear_combination (-4 * Real.pi * a * (n * ((β : ℂ) - S) + n ^ 2)) * Complex.I_sq
  simp_rw [h1]
  rw [tsum_mul_left]
  have h2 := jacobiTheta₂_functional_equation z0 τ0
  unfold jacobiTheta₂ at h2
  rw [h2]
  have h3 : (-Complex.I * τ0) = ((4 * a : ℝ) : ℂ) := by
    simp only [hτ0]; push_cast; linear_combination (-4 * (a : ℂ)) * Complex.I_sq
  have h4 : (1 / (-Complex.I * τ0) ^ (1 / 2 : ℂ)) = ((1 / (2 * Real.sqrt a) : ℝ) : ℂ) := by
    rw [h3]
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_cpow (by positivity)]
    have hs : (4 * a) ^ (1 / 2 : ℝ) = 2 * Real.sqrt a := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]; push_cast; rfl
  rw [h4]
  rw [show ∀ X K E S : ℂ, X * (K * E * S) = K * ((X * E) * S) from fun _ _ _ _ => by ring]
  congr 1
  rw [← tsum_mul_left]
  congr 1
  funext m
  rw [jacobiTheta₂_term, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [hz0, hτ0, hc0]
  field_simp
  linear_combination ((a : ℂ) ^ 2 * (32 * (β : ℂ) * S - 16 * (β : ℂ) ^ 2 - 16 * (S : ℂ) ^ 2)) * Complex.I_sq


/-- The summand of `thetaKernel` (without the factor `√v`). -/
def poissonTerm (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (w : Fin 3 → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (quadForm (cosetPt N s w) : ℂ) * (τ : ℂ)) *
      ((Real.exp (-Real.pi * τ.im * delta z (cosetPt N s w) ^ 2) : ℝ) : ℂ)

/-- `majorant z V = Q(V) + δ_z(V)²/2`. -/
theorem majorant_eq_quadForm (z : ℍ) (V : Fin 3 → ℝ) :
    TernaryThetaMajorant.majorant z V = quadForm V + delta z V ^ 2 / 2 := by
  have hy : z.im ≠ 0 := z.im_pos.ne'
  rw [TernaryThetaCoordinates.majorant_coordinates]
  unfold quadForm delta
  rw [Complex.normSq_apply]
  simp only [UpperHalfPlane.re, UpperHalfPlane.im] at hy ⊢
  field_simp
  ring

theorem norm_poissonTerm (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (w : Fin 3 → ℤ) :
    ‖poissonTerm N s z τ w‖ =
      Real.exp (-(2 * Real.pi * τ.im) * TernaryThetaMajorant.majorant z (cosetPt N s w)) := by
  rw [poissonTerm, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add, majorant_eq_quadForm]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem summable_poissonTerm (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    Summable (poissonTerm N s z τ) := by
  apply Summable.of_norm
  obtain ⟨c, hc, hcK⟩ := TernaryThetaCoercivity.compact_lower (K := {z}) isCompact_singleton
  set d := cosetPt N s 0 with hd
  have hk : 0 < 2 * Real.pi * τ.im * c := by have := τ.im_pos; positivity
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hsum := ((TernaryGaussianLattice.polynomial_gaussian (c := 2 * Real.pi * τ.im * c / 2)
    (by positivity) 0).mul_left (Real.exp (2 * Real.pi * τ.im * c * ‖d‖ ^ 2)))
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => ?_)
  rw [norm_poissonTerm]
  set V := cosetPt N s w with hV
  have h1 : c * ‖V‖ ^ 2 ≤ TernaryThetaMajorant.majorant z V := hcK z rfl V
  have h2 : ‖TernaryGaussianLattice.real w‖ ≤ ‖V‖ + ‖d‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hi : ‖V i - d i‖ ≤ ‖V‖ + ‖d‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm V i) (norm_le_pi_norm d i))
    refine le_trans ?_ hi
    simp only [TernaryGaussianLattice.real, Real.norm_eq_abs]
    have key : ∀ (k : ℝ) (n : ℤ), 1 ≤ k → |(n : ℝ)| ≤ |k * n| := by
      intro k n hk
      rw [abs_mul, abs_of_nonneg (show 0 ≤ k by linarith)]
      nlinarith [abs_nonneg (n : ℝ)]
    fin_cases i
    · have : V 0 - d 0 = 2 * N * (w 0 : ℝ) := by simp [hV, hd, cosetPt]
      simp only [Fin.zero_eta]; rw [this]
      exact key _ _ (by linarith)
    · have : V 1 - d 1 = 2 * (w 1 : ℝ) := by simp [hV, hd, cosetPt]
      simp only [Fin.mk_one]; rw [this]
      exact key _ _ (by norm_num)
    · have : V 2 - d 2 = 2 * N * (w 2 : ℝ) := by simp [hV, hd, cosetPt]
      simp only [Fin.reduceFinMk]; rw [this]
      exact key _ _ (by linarith)
  have h3 : ‖TernaryGaussianLattice.real w‖ ^ 2 ≤ 2 * ‖V‖ ^ 2 + 2 * ‖d‖ ^ 2 := by
    nlinarith [norm_nonneg V, norm_nonneg d, norm_nonneg (TernaryGaussianLattice.real w),
      sq_nonneg (‖V‖ - ‖d‖)]
  simp only [pow_zero, one_mul]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Real.pi * τ.im by have := τ.im_pos; positivity),
    mul_le_mul_of_nonneg_left h3 hk.le]

/-- `ℤ³ ≃ ℤ × (ℤ × ℤ)` ordering the coordinates as `(A, (C, B))`. -/
def triEquiv : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ where
  toFun w := (w 0, w 2, w 1)
  invFun p := ![p.1, p.2.2, p.2.1]
  left_inv w := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem thetaKernel_iterated (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    thetaKernel N s z τ = ((Real.sqrt τ.im : ℝ) : ℂ) *
      ∑' a : ℤ, ∑' c : ℤ, ∑' b : ℤ, poissonTerm N s z τ ![a, b, c] := by
  unfold thetaKernel
  congr 1
  have hs := (summable_poissonTerm N s z τ)
  show ∑' w, poissonTerm N s z τ w = _
  rw [← triEquiv.symm.tsum_eq (fun w => poissonTerm N s z τ w)]
  have hs' : Summable (fun p : ℤ × ℤ × ℤ => poissonTerm N s z τ (triEquiv.symm p)) :=
    (triEquiv.symm.summable_iff).mpr hs
  rw [hs'.tsum_prod]
  refine tsum_congr (fun a => ?_)
  rw [(hs'.prod_factor a).tsum_prod]
  rfl

/-- The `(a, c, m)` term of the Poisson-transformed kernel. -/
def kernelPoissonTerm (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (a c m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 2 * ((s.2.1.val : ℝ) / (2 * N)) : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((s.1.val : ℝ) / (4 * N) + 2 * N * a) ^ 2 : ℝ) * (τ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((s.2.2.val : ℂ) / 2 + 2 * N * c) * (τ : ℂ) - (m : ℂ) / 2) *
          ((((s.2.2.val : ℂ) / 2 + 2 * N * c)) * Complex.normSq (z : ℂ) -
            2 * ((s.1.val : ℂ) / (4 * N) + 2 * N * a) * z.re)) *
        Complex.exp (-Real.pi * (z.im ^ 2 / τ.im : ℝ) *
          (((s.2.2.val : ℂ) / 2 + 2 * N * c) * (τ : ℂ) - (m : ℂ) / 2) ^ 2)

theorem inner_poisson (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (a c : ℤ) :
    ∑' b : ℤ, poissonTerm N s z τ ![a, b, c] =
      ((z.im / (2 * Real.sqrt τ.im) : ℝ) : ℂ) * ∑' m : ℤ, kernelPoissonTerm N s z τ a c m := by
  have hv := τ.im_pos
  have hy := z.im_pos
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set A : ℝ := (s.1.val : ℝ) / (4 * N) + 2 * N * a with hA
  set C : ℝ := (s.2.2.val : ℝ) / 2 + 2 * N * c with hC
  set β : ℝ := (s.2.1.val : ℝ) / (2 * N) with hβ
  set S : ℝ := C * Complex.normSq (z : ℂ) - 2 * A * z.re with hS
  set a' : ℝ := τ.im / z.im ^ 2 with ha'
  have ha'pos : 0 < a' := by positivity
  have h1 : ∀ b : ℤ, poissonTerm N s z τ ![a, b, c] = Complex.exp (2 * Real.pi * Complex.I * ((A ^ 2 : ℝ) : ℂ) * (τ : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((C : ℂ) * τ) * ((β : ℂ) + 2 * b) -
        Real.pi * a' * ((β : ℂ) + 2 * b - S) ^ 2) := by
    intro b
    have hd : delta z (cosetPt N s ![a, b, c]) = (S - (β + 2 * b)) / z.im := by
      simp [delta, cosetPt, hS, hA, hC, hβ]
      try ring
    have hq : quadForm (cosetPt N s ![a, b, c]) = A ^ 2 + (β + 2 * b) * C := by
      simp [quadForm, cosetPt, hA, hC, hβ]
      try ring
    rw [poissonTerm, hd, hq, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [ha']
    push_cast
    field_simp
    ring
  simp_rw [h1]
  rw [tsum_mul_left, gauss_poisson ((C : ℂ) * τ) ha'pos β S, ← mul_assoc, mul_comm _ (((1 / (2 * Real.sqrt a') : ℝ) : ℂ)), mul_assoc, ← tsum_mul_left]
  have hs : Real.sqrt a' = Real.sqrt τ.im / z.im := by
    rw [ha', Real.sqrt_div hv.le, Real.sqrt_sq hy.le]
  have hcoef : (((1 / (2 * Real.sqrt a') : ℝ) : ℂ)) = ((z.im / (2 * Real.sqrt τ.im) : ℝ) : ℂ) := by
    congr 1
    rw [hs]
    have : Real.sqrt τ.im ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    field_simp
  rw [hcoef]
  congr 1
  refine tsum_congr (fun m => ?_)
  rw [kernelPoissonTerm]
  simp only [← Complex.exp_add]
  congr 1
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hvC : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hyC : (z.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [ha', hS, hA, hC, hβ]
  push_cast
  field_simp
  ring

/-- **S1 (kernel_poisson).**  Poisson summation in `B ∈ β + 2ℤ` (`β = r₁/2N`; dual variable `k = m/2`, `m ∈ ℤ`):
`Θ_s(z,τ) = (y/2) Σ_{A ∈ r₀/4N + 2Nℤ} Σ_{C ∈ r₂/2 + 2Nℤ} Σ_{k ∈ ½ℤ} e(kβ) e(A²τ) e((Cτ − k)(C|z|² − 2Ax)) exp(−π(y²/v)(Cτ − k)²)`
(`z = x+iy`, `v = Im τ`).  Complex Gaussian Fourier transform `fourierIntegral_gaussian`,
`Real.tsum_eq_tsum_fourier` (Mathlib `PoissonSummation`).  POS-SHIM1 §1 (re-derived for the R7 coset lattice). -/
theorem kernel_poisson (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    thetaKernel N s z τ =
      ((z.im / 2 : ℝ) : ℂ) * ∑' a : ℤ, ∑' c : ℤ, ∑' m : ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 2 * ((s.2.1.val : ℝ) / (2 * N)) : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((s.1.val : ℝ) / (4 * N) + 2 * N * a) ^ 2 : ℝ) * (τ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((s.2.2.val : ℂ) / 2 + 2 * N * c) * (τ : ℂ) - (m : ℂ) / 2) *
          ((((s.2.2.val : ℂ) / 2 + 2 * N * c)) * Complex.normSq (z : ℂ) -
            2 * ((s.1.val : ℂ) / (4 * N) + 2 * N * a) * z.re)) *
        Complex.exp (-Real.pi * (z.im ^ 2 / τ.im : ℝ) *
          (((s.2.2.val : ℂ) / 2 + 2 * N * c) * (τ : ℂ) - (m : ℂ) / 2) ^ 2) := by
  rw [thetaKernel_iterated]
  have h : ∀ a c : ℤ, ∑' b : ℤ, poissonTerm N s z τ ![a, b, c] =
      ((z.im / (2 * Real.sqrt τ.im) : ℝ) : ℂ) * ∑' m : ℤ, kernelPoissonTerm N s z τ a c m :=
    fun a c => inner_poisson N s z τ a c
  simp_rw [h, tsum_mul_left]
  rw [← mul_assoc]
  have hv := τ.im_pos
  have : ((Real.sqrt τ.im : ℝ) : ℂ) * ((z.im / (2 * Real.sqrt τ.im) : ℝ) : ℂ) = ((z.im / 2 : ℝ) : ℂ) := by
    have : Real.sqrt τ.im ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    rw [← Complex.ofReal_mul]; congr 1; field_simp
  rw [this]
  rfl

/-- Integer arithmetic behind S2: the solutions of `m (1 + 2Nn a) = n` (`N, n ≥ 1`). -/
lemma zero_mode_int (N n m a : ℤ) (hN : 1 ≤ N) (hn : 1 ≤ n) (h : m * (1 + 2 * N * n * a) = n) :
    (a = 0 ∧ m = n) ∨ (N = 1 ∧ n = 1 ∧ a = -1 ∧ m = -1) := by
  have hNn : 1 ≤ N * n := by nlinarith
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · right
    rcases eq_or_lt_of_le (show a ≤ -1 by omega) with rfl | ha2
    · have hD : 1 + 2 * N * n * (-1) < 0 := by nlinarith
      have hm : m < 0 := by
        by_contra hm; push Not at hm; nlinarith
      have h1 : n * (2 * N - 1) ≤ 1 := by nlinarith
      have hn1 : n = 1 := by nlinarith
      subst hn1
      have hN1 : N = 1 := by nlinarith
      subst hN1
      refine ⟨rfl, rfl, rfl, by linarith⟩
    · exfalso
      have hD : 1 + 2 * N * n * a ≤ 1 - 4 * (N * n) := by nlinarith
      have hm : m < 0 := by
        by_contra hm; push Not at hm; nlinarith
      nlinarith
  · left; simpa using h
  · exfalso
    have h1 : N * n ≤ N * n * a := by nlinarith
    have h2 : n ≤ N * n := by nlinarith
    have hD : n < 1 + 2 * N * n * a := by nlinarith
    obtain ⟨D, hDd⟩ : ∃ D, D = 1 + 2 * N * n * a := ⟨_, rfl⟩
    rw [← hDd] at h hD
    have hm : 0 < m := by
      by_contra hm; push Not at hm
      have : m * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm (by omega)
      omega
    have : 1 * D ≤ m * D := mul_le_mul_of_nonneg_right hm (by omega)
    omega

/-- **S2 (zero_mode_freq_one).**  *Corrected statement* (the original integral form was false: for fixed `s` the kernel
is not `1`-periodic in `x`, so terms with `m(1/n + 2Na) ∉ ℤ` do not integrate to `0`, and the prefactor was `y` instead of `y/2`).
For `s = s(n,j) = firstFamily N n j` (`n ∣ 4N`), the `C = 0` terms of the Poisson-transformed kernel of `x`-frequency exactly
`1` (`m·A = 1`, `A = 1/n + 2Na`; only `(a, m) = (0, n)`, and, in the degenerate case `N = n = 1`, also `(−1, −1)`, whose phase is
`e(−j/4)`) sum to `(y/2) · e(nj/4N) · e(τ/n²) · exp(−π n² y²/(4v))` (plus `(y/2)·e(−j/4)·…` if `N = n = 1`).
The `(−1/n,−n/2)` partner belongs to `−s` (accounts for the factor `2` in S3).  POS-SHIM1 §1 (items 3–4), R7 §1. -/
theorem zero_mode_freq_one (N : ℕ) [NeZero N] (n : ℕ) (hn : n ∣ 4 * N) (j : ZMod (period N)) (z τ : ℍ) :
    ((z.im / 2 : ℝ) : ℂ) * ∑' a : ℤ, ∑' m : ℤ,
      (if (m : ℝ) * (1 / (n : ℝ) + 2 * N * a) = 1 then
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 2 * (((firstFamily N n j).2.1.val : ℝ) / (2 * N)) : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((firstFamily N n j).1.val : ℝ) / (4 * N) + 2 * N * a) ^ 2 : ℝ) * (τ : ℂ)) *
        Complex.exp (-Real.pi * (z.im ^ 2 / τ.im : ℝ) * (-(m : ℂ) / 2) ^ 2)
      else 0) =
      ((z.im / 2 : ℝ) : ℂ) *
        (e ((n : ℝ) * (j.val : ℝ) / (4 * N)) + if N = 1 ∧ n = 1 then e (-((j.val : ℝ) / 4)) else 0) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / (n : ℂ) ^ 2) *
        ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * z.im ^ 2 / (4 * τ.im)) : ℝ) : ℂ) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h; have := NeZero.ne N; simp_all
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hval : ((firstFamily N n j).1.val : ℝ) = 4 * N / n := by
    have hlt : 4 * N / n < 2 * (width N) ^ 2 := by
      have h1 : 4 * N / n ≤ 4 * N := Nat.div_le_self _ _
      have h2 : N ≤ N * N := Nat.le_mul_self N
      have : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      unfold width; nlinarith
    have : (firstFamily N n j).1.val = 4 * N / n := by
      unfold firstFamily
      exact ZMod.val_natCast_of_lt hlt
    rw [this, Nat.cast_div hn (by exact_mod_cast hnR)]
    push_cast; ring
  have hA : ∀ a : ℤ, ((firstFamily N n j).1.val : ℝ) / (4 * N) + 2 * N * a = 1 / n + 2 * N * a := by
    intro a; rw [hval]; field_simp
  have hr1 : (firstFamily N n j).2.1.val = j.val := rfl
  -- the common value of the nonvanishing terms
  set T : ℤ → ℤ → ℂ := fun a m =>
    (if (m : ℝ) * (1 / (n : ℝ) + 2 * N * a) = 1 then
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / 2 * (((firstFamily N n j).2.1.val : ℝ) / (2 * N)) : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((firstFamily N n j).1.val : ℝ) / (4 * N) + 2 * N * a) ^ 2 : ℝ) * (τ : ℂ)) *
        Complex.exp (-Real.pi * (z.im ^ 2 / τ.im : ℝ) * (-(m : ℂ) / 2) ^ 2)
      else 0) with hT
  have hkey : ∀ a m : ℤ, T a m ≠ 0 → (a = 0 ∧ m = n) ∨ (N = 1 ∧ n = 1 ∧ a = -1 ∧ m = -1) := by
    intro a m h
    have hc : (m : ℝ) * (1 / (n : ℝ) + 2 * N * a) = 1 := by
      by_contra hc; apply h; simp only [hT]; rw [if_neg hc]
    have : (m : ℝ) * (1 + 2 * N * n * a) = n := by
      field_simp at hc; linarith
    have h2 : m * (1 + 2 * (N : ℤ) * n * a) = n := by exact_mod_cast this
    rcases zero_mode_int N n m a (by exact_mod_cast hNR) (by exact_mod_cast hn0) h2 with h3 | ⟨h3, h4, h5, h6⟩
    · left; exact ⟨h3.1, by exact_mod_cast h3.2⟩
    · right; exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, h5, h6⟩
  -- value at (0, n)
  have hmain : T 0 n = e ((n : ℝ) * (j.val : ℝ) / (4 * N)) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / (n : ℂ) ^ 2) *
        ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * z.im ^ 2 / (4 * τ.im)) : ℝ) : ℂ) := by
    have hc : ((n : ℤ) : ℝ) * (1 / (n : ℝ) + 2 * N * ((0 : ℤ) : ℝ)) = 1 := by
      push_cast; simp [hnR]
    simp only [hT]
    rw [if_pos hc, hr1, hval]
    unfold e
    rw [Complex.ofReal_exp]
    simp only [← Complex.exp_add]
    congr 1
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    have hvC : (τ.im : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
    push_cast
    field_simp
    ring
  by_cases hex : N = 1 ∧ n = 1
  · obtain ⟨hN1, hn1⟩ := hex
    have hN1R : (N : ℝ) = 1 := by exact_mod_cast hN1
    have hn1R : (n : ℝ) = 1 := by exact_mod_cast hn1
    have hN1C : (N : ℂ) = 1 := by exact_mod_cast hN1
    have hn1C : (n : ℂ) = 1 := by exact_mod_cast hn1
    have hmain' : T (-1) (-1) = e (-((j.val : ℝ) / 4)) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / (n : ℂ) ^ 2) *
        ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * z.im ^ 2 / (4 * τ.im)) : ℝ) : ℂ) := by
      have hc : (((-1 : ℤ)) : ℝ) * (1 / (n : ℝ) + 2 * N * (((-1 : ℤ)) : ℝ)) = 1 := by
        push_cast; rw [hN1R, hn1R]; norm_num
      simp only [hT]
      rw [if_pos hc, hr1, hval]
      unfold e
      rw [Complex.ofReal_exp]
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      rw [hN1C, hn1C]
      ring
    have hin : ∀ a : ℤ, a ≠ 0 → a ≠ -1 → ∑' m : ℤ, T a m = 0 := by
      intro a h0 h1
      refine (tsum_congr fun m => ?_).trans tsum_zero
      by_contra hne
      rcases hkey a m hne with h | h
      · exact h0 h.1
      · exact h1 h.2.2.1
    have h0 : ∑' m : ℤ, T 0 m = T 0 n := by
      refine tsum_eq_single (n : ℤ) fun m hm => ?_
      by_contra hne
      rcases hkey 0 m hne with h | h
      · exact hm h.2
      · exact absurd h.2.2.1 (by norm_num)
    have h1 : ∑' m : ℤ, T (-1) m = T (-1) (-1) := by
      refine tsum_eq_single (-1 : ℤ) fun m hm => ?_
      by_contra hne
      rcases hkey (-1) m hne with h | h
      · exact absurd h.1 (by norm_num)
      · exact hm h.2.2.2
    have hout : ∑' a : ℤ, ∑' m : ℤ, T a m = T 0 n + T (-1) (-1) := by
      rw [tsum_eq_sum (s := {0, -1}) (fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        exact hin a ha.1 ha.2), Finset.sum_pair (by norm_num), h0, h1]
    rw [hout, hmain, hmain', if_pos ⟨hN1, hn1⟩]
    ring
  · have hin : ∀ a : ℤ, a ≠ 0 → ∑' m : ℤ, T a m = 0 := by
      intro a h0
      refine (tsum_congr fun m => ?_).trans tsum_zero
      by_contra hne
      rcases hkey a m hne with h | h
      · exact h0 h.1
      · exact hex ⟨h.1, h.2.1⟩
    have h0 : ∑' m : ℤ, T 0 m = T 0 n := by
      refine tsum_eq_single (n : ℤ) fun m hm => ?_
      by_contra hne
      rcases hkey 0 m hne with h | h
      · exact hm h.2
      · exact hex ⟨h.1, h.2.1⟩
    have hout : ∑' a : ℤ, ∑' m : ℤ, T a m = T 0 n := by
      rw [tsum_eq_single 0 (fun a ha => hin a ha), h0]
    rw [hout, hmain, if_neg hex]
    ring

/-! ### S3a split: Fubini (S3a-i), covariance orbit sum (S3a-ii), unfolding (S3a-iii), strip integrability (S3a-iv) -/

/-- The stabiliser `Γ_∞ = ⟨T⟩` of the cusp `∞` in `PSL₂(ℤ)` (acting on `ℍ` through `EffectiveModular`). -/
def infStab : Subgroup HyperbolicQuotient.EffectiveModular :=
  Subgroup.zpowers (HyperbolicQuotient.effectiveProjection ModularGroup.T)

/-- The Poincaré-type orbit sum `Σ_{γ ∈ Γ_∞\PSL₂(ℤ)} P(γ τ)` (via the representatives of `PSL₂(ℤ)/Γ_∞`,
`γ = (g.out)⁻¹`; meaningful for `P` that is `1`-periodic). -/
def orbitSumInf (P : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ∑' c : HyperbolicQuotient.EffectiveModular ⧸ infStab, P ((Quotient.out c)⁻¹ • τ)

/-- The `x`-frequency-1 coefficient (at height `y`) of the projected even kernel paired with `G`, at `τ`:
`√v Σ_r conj(G_r τ) ∫₀¹ e(−x) Θ^U_r(x+iy, τ) dx`. -/
def pairingCoeff (N : ℕ) [NeZero N] (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ) (τ : ℍ) : ℂ :=
  (AffineCompactAdjoint.evenWeight τ : ℂ) * ∑ r, star (G r τ) *
    UnitIntervalFourier.coeff
      (fun x => TernaryThetaAffineProjectedKernels.even N r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ) 1

open TernaryThetaAffineSourceSpace TernaryThetaAffineProjectedRegularity in
/-- Compact-uniform version of `TernaryThetaAffineProjectedInverseConvergence.raw_bound`: the even projected kernel jet
is bounded uniformly in `z ∈ K` (`K` compact) for `Im τ ≥ δ`. -/
theorem kernelJet_bound_compact (b : Bool) (N : ℕ) [NeZero N] (r : Residues (width N) (period N))
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ τ : ℍ, δ ≤ τ.im →
      ‖TernaryThetaAffineProjectedRegularity.kernelJet b N r z 0 0 (τ.re, τ.im)‖ ≤ B := by
  have h (s : Residues (width N) (period N)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ τ : ℍ, δ ≤ τ.im →
      (1:ℝ) * ‖PlaneJetSeries.sumJet
        (TernaryThetaRectangularTauJets.jet b (width N) (period N) s
          (TernaryThetaSelectedDilation.halfSource z)) 0 0 (τ.re, τ.im)‖ ≤ C := by
    obtain ⟨C, hC, t, hb⟩ := TernaryThetaHalfJetEnvelope.sumJet_bound b (width N) (period N) s hδ 0 0
    have hc : Continuous (fun z : ℍ =>
        TernaryThetaHalfComponentIntegrability.evenKernel (width N) (period N) s z t) :=
      (TernaryThetaHalfComponentIntegrability.continuous_evenKernel _ _ s).comp
        (continuous_id.prodMk continuous_const)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C * max M 0, mul_nonneg hC (le_max_right _ _), fun z hz τ hτ => ?_⟩
    rw [one_mul]
    exact (hb z (τ.re, τ.im) hτ).trans (mul_le_mul_of_nonneg_left
      ((hM z hz).trans (le_max_left _ _)) hC)
  choose B hB hb using h
  refine ⟨‖(Fintype.card (image N) : ℂ)⁻¹‖ * ∑ g : image N, B (g.val r),
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun g _ => hB (g.val r))), ?_⟩
  intro z hz τ hτ
  change ‖(Fintype.card (image N) : ℂ)⁻¹ * ∑ g : image N, _‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun g _ => by simpa only [one_mul] using hb (g.val r) z hz τ hτ)

/-- **S3a-i (fubini_fdo).**  Fubini: the first Fourier coefficient of `M_U F = θ(projectU θ*F)` at height `y` is the
`fdo`-integral of `pairingCoeff`, which is integrable.  Proof: `AffineVectorInverse.even` is `∫_{fdo}` of an integrand
jointly integrable in `(x, τ)` over `[0,1] × fdo` (kernel majorant `TernaryThetaMajorant`, `IsRegTest` cusp decay of `F`
and polynomial growth of `G = shintaniVecU`; cf. `AffineVectorInverse.even_integrable` and
`AffineCompactAdjoint.even_integrable_triple`), then `integral_integral_swap`. -/
theorem fubini_fdo {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (pairingCoeff (q * q) (shintaniVecU false F) y) ModularGroup.fdo ∧
      SmoothInfinityCoefficient.coefficient (MvecU (q := q) false F) 1 y =
        ∫ τ in ModularGroup.fdo, pairingCoeff (q * q) (shintaniVecU false F) y τ := by
  set G := shintaniVecU (q := q) false F with hG
  set N := q * q with hN
  have hGc : ∀ r, Continuous (G r) := shintaniVecU_continuous false hF.2.toRegularRep
  have hGr : ∀ r, HalfPlaneRapidDecay.Rapid (G r) := shintaniVecU_rapid false hF.2.toRegularRep
  have hcurve : Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ)) := by
    have : (fun x : ℝ => (⟨x, y⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  let φ : ℝ → ℍ := fun x => UpperHalfPlane.mk (⟨x, y⟩ : ℂ) hy
  have hφc : Continuous φ := UpperHalfPlane.isEmbedding_coe.continuous_iff.2 hcurve
  have hφ : ∀ x : ℝ, UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = φ x := fun x =>
    UpperHalfPlane.ofComplex_apply_of_im_pos hy
  have hKc : IsCompact (φ '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hφc
  have hA := fun r => kernelJet_bound_compact false N r hKc (δ := 1 / 2) (by norm_num)
  choose A hA0 hAb using hA
  have hB := fun r => hGr r 1
  choose B hB0 hBb using hB
  -- the integrand
  let ev : Residues (width N) (period N) → ℝ → ℍ → ℂ := fun r x τ =>
    TernaryThetaAffineProjectedKernels.even N r (φ x) τ
  have hevc : ∀ r, Continuous (fun p : ℝ × ℍ => ev r p.1 p.2) := fun r =>
    (TernaryThetaAffineProjectedDoubleIntegral.continuous_kernel false N r).comp
      (f := fun p : ℝ × ℍ => (φ p.1, p.2)) ((hφc.comp continuous_fst).prodMk continuous_snd)
  let H : ℝ × ℍ → ℂ := fun p => CuspFourierPhase.phase (-1) p.1 *
    ((AffineCompactAdjoint.evenWeight p.2 : ℂ) * ∑ r, star (G r p.2) * ev r p.1 p.2)
  have hHc : Continuous H := by
    refine (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_fst))).mul ?_
    refine (Complex.continuous_ofReal.comp (AffineCompactAdjoint.continuous_evenWeight.comp
      continuous_snd)).mul (continuous_finset_sum _ fun r _ => ?_)
    exact ((hGc r).comp continuous_snd).star.mul (hevc r)
  have hbound : ∀ p : ℝ × ℍ, p.1 ∈ Set.Ico (0 : ℝ) 1 → p.2 ∈ ModularGroup.fdo →
      ‖H p‖ ≤ ∑ r, A r * B r := by
    intro p hp1 hp2
    have hv := RapidPeterssonPairing.fdo_height hp2
    have hmem : φ p.1 ∈ φ '' Set.Icc (0 : ℝ) 1 := ⟨p.1, ⟨hp1.1, hp1.2.le⟩, rfl⟩
    have hrw : H p = CuspFourierPhase.phase (-1) p.1 * ∑ r,
        ((AffineCompactAdjoint.evenWeight p.2 : ℂ) * ev r p.1 p.2) * star (G r p.2) := by
      simp only [H]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hrw, norm_mul, CuspFourierPhase.norm_phase, one_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    have hw := TernaryThetaAffineProjectedPairBounds.weighted_kernel false N r (φ p.1) p.2
    have hw' : ((AffineCompactAdjoint.evenWeight p.2 : ℝ) : ℂ) * ev r p.1 p.2 =
        (p.2.im : ℂ) * TernaryThetaAffineProjectedRegularity.kernelJet false N r (φ p.1) 0 0
          (p.2.re, p.2.im) := hw
    rw [norm_mul, hw', norm_mul, Complex.norm_real, Real.norm_of_nonneg p.2.im_pos.le, norm_star]
    have h1 := hAb r (φ p.1) hmem p.2 hv
    have h2 := hBb r p.2 hv
    simp only [pow_one] at h2
    calc p.2.im * _ * ‖G r p.2‖ = (‖TernaryThetaAffineProjectedRegularity.kernelJet false N r
          (φ p.1) 0 0 (p.2.re, p.2.im)‖) * (p.2.im * ‖G r p.2‖) := by ring
      _ ≤ A r * B r := mul_le_mul h1 h2 (by positivity) (hA0 r)
  haveI : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    ⟨by simpa using HyperbolicQuotient.volume_fdo_lt_top⟩
  have hint : Integrable H ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod
      (volume.restrict ModularGroup.fdo)) := by
    rw [Measure.prod_restrict]
    refine Integrable.mono' (g := fun _ => ∑ r, A r * B r) ?_
      hHc.aestronglyMeasurable ?_
    · refine integrableOn_const ?_ (C := ∑ r, A r * B r)
      rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top (by simp) HyperbolicQuotient.volume_fdo_lt_top).ne
    · filter_upwards [ae_restrict_mem (measurableSet_Ico.prod
        ModularGroup.isOpen_fdo.measurableSet)] with p hp
      exact hbound p hp.1 hp.2
  have hpair : ∀ τ : ℍ, ∫ x in Set.Ico (0 : ℝ) 1, H (x, τ) =
      pairingCoeff N G y τ := by
    intro τ
    have hr : ∀ r, IntegrableOn (fun x : ℝ => CuspFourierPhase.phase (-1) x * ev r x τ)
        (Set.Ico (0 : ℝ) 1) := fun r =>
      (Continuous.integrableOn_Icc (a := 0) (b := 1)
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        ((hevc r).comp (continuous_id.prodMk continuous_const)))).mono_set Set.Ico_subset_Icc_self
    have hH : ∀ x, H (x, τ) = ∑ r, ((AffineCompactAdjoint.evenWeight τ : ℂ) * star (G r τ)) *
        (CuspFourierPhase.phase (-1) x * ev r x τ) := by
      intro x
      simp only [H, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hH]
    rw [integral_finset_sum _ fun r _ => (hr r).const_mul _]
    unfold pairingCoeff UnitIntervalFourier.coeff
    simp only [hφ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, mul_assoc]
  have hpairF : (fun τ => ∫ x in Set.Ico (0 : ℝ) 1, H (x, τ)) = pairingCoeff N G y :=
    funext hpair
  refine ⟨?_, ?_⟩
  · rw [← hpairF]
    exact hint.integral_prod_right
  · have hswap := integral_integral_swap (f := fun x τ => H (x, τ)) hint
    rw [← hpairF, ← hswap]
    unfold SmoothInfinityCoefficient.coefficient UnitIntervalFourier.coeff
    simp only [hφ]
    refine setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
    simp only [MvecU, AffineVectorInverse.even, H, ev]
    rw [integral_const_mul]

/-- Each summand `zeroModeTerm` is `1`-periodic in `u` (for `n ∣ 4N`): the `T`-phase `e(1/n²)` of
`G (s(n,j))` is cancelled by the phase of `e(τ/n²)`; for `v ≤ 0` the factor `√v` vanishes. -/
theorem zeroModeTerm_periodic {F : ℍ → ℂ} (b : Bool) {n : ℕ} (hn : n ∣ 4 * (q * q)) (j : ZMod (period (q * q)))
    (y u v : ℝ) :
    zeroModeTerm (q * q) (shintaniVecU b F) y n j (u + 1) v = zeroModeTerm (q * q) (shintaniVecU b F) y n j u v := by
  by_cases hv : 0 < v
  swap
  · have : Real.sqrt v = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hv)
    simp [zeroModeTerm, this]
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h; have := NeZero.ne (q * q); simp_all
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  set τ : ℍ := ⟨⟨u, v⟩, hv⟩ with hτ
  have h1 : UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ) = τ := UpperHalfPlane.ofComplex_apply_of_im_pos hv
  have h2 : UpperHalfPlane.ofComplex (⟨u + 1, v⟩ : ℂ) = TernaryThetaCosetTranslation.translate τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hv]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [TernaryThetaCosetTranslation.translate, hτ]
  have hT := shintaniVecU_T (q := q) b F (firstFamily (q * q) n j) τ
  rw [T_firstFamily (q * q) hn] at hT
  have hex : Complex.exp (2 * Real.pi * Complex.I * (⟨u + 1, v⟩ : ℂ) / (n : ℂ) ^ 2) =
      Complex.exp (2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2) *
        e (1 / (n : ℝ) ^ 2) := by
    rw [e, ← Complex.exp_add]
    congr 1
    have : (⟨u + 1, v⟩ : ℂ) = (⟨u, v⟩ : ℂ) + 1 := by apply Complex.ext <;> simp
    rw [this]; push_cast; field_simp
  have hnorm : star (e (1 / (n : ℝ) ^ 2)) * e (1 / (n : ℝ) ^ 2) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', e, Complex.norm_exp_ofReal_mul_I]; simp
  simp only [zeroModeTerm, h1, h2, hT, hex, star_mul']
  linear_combination (((Real.sqrt v * y : ℝ) : ℂ) * star (shintaniVecU (q := q) b F (firstFamily (q * q) n j) τ) *
    e ((n : ℝ) * (j.val : ℝ) / (4 * (q * q : ℕ))) *
    Complex.exp (2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2) *
    ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * y ^ 2 / (4 * v)) : ℝ) : ℂ)) * hnorm

end DirichletWeylBound.POS.Unit.Xi
