module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Shim1Base
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MixedModelS
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Lattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitIntervalFourierTsum
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicFourierAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.LatticeUnfold

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ S3a-ii′: the mixed-model route to `pairingCoeff_orbit` (replaces the stuck)

We never need the Weil representation `ρ(γ)` for general `γ`.  Group the Poisson terms of `kernel_poisson`
(`kernelPoissonTerm N s z τ a c m`; `C = (r₂ + 4Nc)/2`, `k = m/2`) by the **class** `v = (2C, −m) ∈ ℤ²`
(i.e. the row vector of the linear form `Cτ + ℓ`, `ℓ = −k`), summing over the free variable `a` AND over the residue `r` inside the pairing:

`Pcl G y v τ := evenWeight τ · Σ_r conj(G_r τ) · coeff_x( classKernel r (x+iy) τ v ) 1`.

Then (all `G = shintaniVecU false F`):

* `pairingCoeff_eq_tsum` (**L1**): `pairingCoeff = Σ'_{v ∈ ℤ²} Pcl v` (summable);
* `Pcl_T` (**L2**), `Pcl_S` (**L3**): `Pcl v (T τ) = Pcl (v T) τ`, `Pcl v (S τ) = Pcl (v S) τ` (rows, right action);
* `Pcl_neg` (**L7**): `Pcl (−v) = Pcl v` (`G(−s) = G(s)`);
* `Pcl_zero_mode` (**L5**): `Pcl 0 = 0`, `Pcl (0,n) = ½ Σ_j zeroModeTerm n j` for `n ∣ 4N`, `0` for `n ∤ 4N`;
* `lattice_unfold` (**L6**, local copy of the statement of): `Σ'_{v} f v = f 0 + 2 Σ_{n ≥ 1} orbitSumInf (f (0,n))`.

`law_SL2Z_pair` (**L4**) extends the `S`, `T` laws to all of `SL₂(ℤ)` (proved here; the abstract version is).

**Constant.**  `zeroModeTerm` carries `y` (not `y/2`: it already contains the `±s` partner), so
`Pcl (0,n) = ½ Σ_j zeroModeTerm`, and `Σ_{v≠0} = 2 Σ_n orbit(Pcl (0,n)) = orbitSumInf zeroModeP`: the constant in
`pairingCoeff_orbit` is `1`, not `2` (the statements downstream were adjusted accordingly).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open HyperbolicQuotient UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open scoped Classical MatrixGroups Matrix

variable {q : ℕ} [NeZero q]

/-! ### Leaves -/

/-! ### L1 sub-lemmas -/

/-- The point `x + iy ∈ ℍ` (for `y > 0`). -/
abbrev zx (y : ℝ) (x : ℝ) : ℍ := UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)

theorem zx_im {y : ℝ} (hy : 0 < y) (x : ℝ) : (zx y x).im = y := by
  have : 0 < (⟨x, y⟩ : ℂ).im := hy
  rw [zx, UpperHalfPlane.ofComplex_apply_of_im_pos this]; rfl

theorem zx_re {y : ℝ} (hy : 0 < y) (x : ℝ) : (zx y x).re = x := by
  have : 0 < (⟨x, y⟩ : ℂ).im := hy
  rw [zx, UpperHalfPlane.ofComplex_apply_of_im_pos this]; rfl

theorem continuous_zx {y : ℝ} (hy : 0 < y) : Continuous (zx y) := by
  have hcurve : Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ)) := by
    have : (fun x : ℝ => (⟨x, y⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have h : zx y = fun x => UpperHalfPlane.mk (⟨x, y⟩ : ℂ) hy := funext fun x =>
    UpperHalfPlane.ofComplex_apply_of_im_pos hy
  rw [h]
  exact UpperHalfPlane.isEmbedding_coe.continuous_iff.2 hcurve

/-- Fourier coefficients commute with finite sums of continuous functions. -/
theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x => ∑ i ∈ s, f i x) n = ∑ i ∈ s, UnitIntervalFourier.coeff (f i) n := by
  unfold UnitIntervalFourier.coeff
  simp_rw [Finset.mul_sum]
  refine integral_finset_sum _ fun i _ => ?_
  refine (Continuous.integrableOn_Icc ?_).mono_set Ico_subset_Icc_self
  have : Continuous (CuspFourierPhase.phase (-n)) := by unfold CuspFourierPhase.phase CuspFourierPhase.frequency; fun_prop
  exact this.mul (hf i)

theorem thetaKernel_eq_Knorm (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    thetaKernel N s z τ = Knorm N false s z τ := by
  rw [Knorm_eq]
  simp only [kfac, thetaKernel]
  congr 1
  refine tsum_congr fun w => ?_
  simp only [ampl, TernaryThetaCosetTranslation.e]
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, majorant_eq_quad_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem continuous_theta_zx (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y) (τ : ℍ) :
    Continuous (fun x : ℝ => thetaKernel N s (zx y x) τ) := by
  simp_rw [thetaKernel_eq_Knorm]
  exact (continuous_Knorm N false s).comp ((continuous_zx hy).prodMk continuous_const)

/-- (i) pairing with the projected kernel = pairing with the unprojected `thetaKernel`. -/
theorem pairingCoeff_eq_theta (N : ℕ) [NeZero N] (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ)
    (hy : 0 < y) (τ : ℍ) (hG : (fun r => G r τ) ∈ FinitePermutationProjector.fixed (imageU N)) :
    pairingCoeff N G y τ = (AffineCompactAdjoint.evenWeight τ : ℂ) * ∑ r, star (G r τ) *
      UnitIntervalFourier.coeff (fun x => thetaKernel N r (zx y x) τ) 1 := by
  set u : Residues (width N) (period N) → ℂ :=
    fun r => UnitIntervalFourier.coeff (fun x => thetaKernel N r (zx y x) τ) 1 with hu
  have hle : TernaryThetaAffineSourceSpace.image N ≤ imageU N := fun h hh =>
    Subgroup.subset_closure (Or.inl hh)
  have hGf : (fun r => G r τ) ∈ FinitePermutationProjector.fixed (TernaryThetaAffineSourceSpace.image N) :=
    fun h r => hG ⟨h.val, hle h.property⟩ r
  have hE : ∀ r, UnitIntervalFourier.coeff
      (fun x => TernaryThetaAffineProjectedKernels.even N r (zx y x) τ) 1 =
      FinitePermutationProjector.project (TernaryThetaAffineSourceSpace.image N) u r := by
    intro r
    have hf : (fun x => TernaryThetaAffineProjectedKernels.even N r (zx y x) τ) = fun x =>
        (Fintype.card (TernaryThetaAffineSourceSpace.image N) : ℂ)⁻¹ *
          ∑ h : TernaryThetaAffineSourceSpace.image N, thetaKernel N (h.val r) (zx y x) τ := by
      funext x
      simp only [TernaryThetaAffineProjectedKernels.even, TernaryThetaAffineSourceSpace.project,
        FinitePermutationProjector.linear, LinearMap.coe_mk, AddHom.coe_mk, FinitePermutationProjector.project,
        thetaKernel_eq_Knorm]
      rfl
    rw [hf, coeff_const_mul', coeff_finset_sum _ _ (fun h => continuous_theta_zx N _ y hy τ)]
    rfl
  unfold pairingCoeff
  simp_rw [hE]
  congr 1
  have h1 := FinitePermutationProjector.project_self_adjoint (TernaryThetaAffineSourceSpace.image N) u (fun r => G r τ)
  rw [FinitePermutationProjector.project_eq_self _ hGf] at h1
  unfold FinitePermutationProjector.gram at h1
  simp only [Complex.star_def] at h1 ⊢
  refine Eq.trans (Finset.sum_congr rfl fun r _ => mul_comm _ _) (h1.trans (Finset.sum_congr rfl fun r _ => mul_comm _ _))

/-- The exponent of the (dual) Gaussian: `v p² + v y² q²/2 + y² r²/(2v)`. -/
def dualQ (v y u x A C k : ℝ) : ℝ :=
  v * (A - C * x) ^ 2 + v * y ^ 2 * C ^ 2 / 2 + y ^ 2 * (C * u - k) ^ 2 / (2 * v)

theorem norm_kernelPoissonTerm (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (a c m : ℤ) :
    ‖kernelPoissonTerm N s z τ a c m‖ =
      Real.exp (-(2 * Real.pi) * dualQ τ.im z.im τ.re z.re
        ((s.1.val : ℝ) / (4 * N) + 2 * N * a) ((s.2.2.val : ℝ) / 2 + 2 * N * c) ((m : ℝ) / 2)) := by
  have hv := τ.im_pos
  have hvC : (τ.im : ℝ) ≠ 0 := hv.ne'
  unfold kernelPoissonTerm dualQ
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hA : ((s.1.val : ℂ) / (4 * N) + 2 * N * a) = ((((s.1.val : ℝ) / (4 * N) + 2 * N * a : ℝ)) : ℂ) := by
    push_cast; ring
  have hC : ((s.2.2.val : ℂ) / 2 + 2 * N * c) = ((((s.2.2.val : ℝ) / 2 + 2 * N * c : ℝ)) : ℂ) := by
    push_cast; ring
  simp only [hA, hC]
  generalize ((s.1.val : ℝ) / (4 * N) + 2 * N * a) = A
  generalize ((s.2.2.val : ℝ) / 2 + 2 * N * c) = C
  generalize ((s.2.1.val : ℝ) / (2 * N)) = β
  simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  field_simp
  ring

theorem dual_real_bound (n R0 R2 X u x A C k a c m : ℝ) (hn : 1 ≤ n) (hx : x ^ 2 ≤ X ^ 2)
    (hA : A = R0 / (4 * n) + 2 * n * a) (hC : C = R2 / 2 + 2 * n * c) (hk : k = m / 2) :
    a ^ 2 + c ^ 2 + m ^ 2 ≤
      (9 + X ^ 2 + 8 * u ^ 2) * ((A - C * x) ^ 2 + C ^ 2 + (C * u - k) ^ 2) + (R0 ^ 2 + R2 ^ 2) := by
  have hn0 : 0 < n := by linarith
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  -- c
  have hc : 4 * c ^ 2 ≤ 2 * C ^ 2 + R2 ^ 2 / 2 := by
    have h1 : 4 * c ^ 2 ≤ (2 * n * c) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hn2 (sq_nonneg c)]
    have h2 : 2 * n * c = C - R2 / 2 := by rw [hC]; ring
    rw [h2] at h1
    nlinarith [sq_nonneg (C + R2 / 2)]
  -- a
  have ha : 4 * a ^ 2 ≤ 3 * (A - C * x) ^ 2 + 3 * X ^ 2 * C ^ 2 + 3 * R0 ^ 2 / 16 := by
    have h1 : 4 * a ^ 2 ≤ (2 * n * a) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hn2 (sq_nonneg a)]
    have h2 : 2 * n * a = (A - C * x) + C * x - R0 / (4 * n) := by rw [hA]; ring
    have h3 : (R0 / (4 * n)) ^ 2 ≤ R0 ^ 2 / 16 := by
      rw [div_pow, mul_pow]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg R0]
    have h4 : (C * x) ^ 2 ≤ X ^ 2 * C ^ 2 := by nlinarith [sq_nonneg C]
    rw [h2] at h1
    have h5 : ∀ P Q S : ℝ, (P + Q - S) ^ 2 ≤ 3 * (P ^ 2 + Q ^ 2 + S ^ 2) := fun P Q S => by
      nlinarith [sq_nonneg (P - Q), sq_nonneg (P + S), sq_nonneg (Q + S)]
    have := h5 (A - C * x) (C * x) (R0 / (4 * n))
    rw [show A - C * x + C * x - R0 / (4 * n) = (A - C * x) + C * x - R0 / (4 * n) from rfl] at h1
    linarith
  have hm : m ^ 2 ≤ 8 * u ^ 2 * C ^ 2 + 8 * (C * u - k) ^ 2 := by
    have : m = 2 * (C * u - (C * u - k)) := by rw [hk]; ring
    rw [this]
    nlinarith [sq_nonneg (C * u + (C * u - k))]
  nlinarith [sq_nonneg C, sq_nonneg (A - C * x), sq_nonneg (C * u - k), mul_nonneg (sq_nonneg X) (sq_nonneg C),
    mul_nonneg (sq_nonneg u) (sq_nonneg C)]

theorem dualQ_lower (v y u x A C k : ℝ) (hv : 0 < v) (hy : 0 < y) :
    min v (min (v * y ^ 2 / 2) (y ^ 2 / (2 * v))) * ((A - C * x) ^ 2 + C ^ 2 + (C * u - k) ^ 2) ≤
      dualQ v y u x A C k := by
  unfold dualQ
  have h1 : min v (min (v * y ^ 2 / 2) (y ^ 2 / (2 * v))) ≤ v := min_le_left _ _
  have h2 : min v (min (v * y ^ 2 / 2) (y ^ 2 / (2 * v))) ≤ v * y ^ 2 / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min v (min (v * y ^ 2 / 2) (y ^ 2 / (2 * v))) ≤ y ^ 2 / (2 * v) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have e : y ^ 2 * (C * u - k) ^ 2 / (2 * v) = y ^ 2 / (2 * v) * (C * u - k) ^ 2 := by ring
  rw [e]
  have : v * y ^ 2 * C ^ 2 / 2 = v * y ^ 2 / 2 * C ^ 2 := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (A - C * x)), mul_le_mul_of_nonneg_right h2 (sq_nonneg C),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg (C * u - k))]

theorem summable_gauss3 {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ × ℤ => Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2))) := by
  have h1 : Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    simpa using TernaryGaussianLattice.integer_gaussian hc 0
  have hn : ∀ n : ℤ, 0 ≤ Real.exp (-c * (n : ℝ) ^ 2) := fun _ => (Real.exp_pos _).le
  have h2 : Summable (fun p : ℤ × ℤ => Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2)) :=
    Summable.mul_of_nonneg (f := fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2))
      (g := fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) h1 h1 hn hn
  have h3 : Summable (fun p : ℤ × ℤ × ℤ => Real.exp (-c * (p.1 : ℝ) ^ 2) *
      (Real.exp (-c * (p.2.1 : ℝ) ^ 2) * Real.exp (-c * (p.2.2 : ℝ) ^ 2))) :=
    Summable.mul_of_nonneg (f := fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2))
      (g := fun p : ℤ × ℤ => Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2)) h1 h2 hn
      (fun p => mul_nonneg (hn _) (hn _))
  refine h3.congr fun p => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- A uniform (in `|x| ≤ X`) summable Gaussian majorant of the dual Poisson terms. -/
theorem exists_dual_majorant (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (X u v y : ℝ)
    (hv : 0 < v) (hy : 0 < y) :
    ∃ M : ℤ × ℤ × ℤ → ℝ, Summable M ∧ ∀ x : ℝ, |x| ≤ X → ∀ a c m : ℤ,
      Real.exp (-(2 * Real.pi) * dualQ v y u x ((s.1.val : ℝ) / (4 * N) + 2 * N * a)
        ((s.2.2.val : ℝ) / 2 + 2 * N * c) ((m : ℝ) / 2)) ≤ M (a, c, m) := by
  set α := min v (min (v * y ^ 2 / 2) (y ^ 2 / (2 * v))) with hα
  have hα0 : 0 < α := lt_min hv (lt_min (by positivity) (by positivity))
  set Λ : ℝ := 9 + X ^ 2 + 8 * u ^ 2 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set K0 : ℝ := (s.1.val : ℝ) ^ 2 + (s.2.2.val : ℝ) ^ 2 with hK0
  set γ : ℝ := 2 * Real.pi * (α / Λ) with hγ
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
  have h6 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * Real.pi)
  rw [hγ]
  linarith [h6]

/-- The reindexing `(a, c, m) ↦ (v, a)`, `v = (r₂ + 4Nc, −m)`. -/
def clsIdx (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (p : ℤ × ℤ × ℤ) : (Fin 2 → ℤ) × ℤ :=
  (![(s.2.2.val : ℤ) + 4 * N * p.2.1, -p.2.2], p.1)

theorem clsIdx_injective (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) :
    Function.Injective (clsIdx N s) := by
  have hN : (4 * (N : ℤ)) ≠ 0 := by have := NeZero.ne N; omega
  rintro ⟨a, c, m⟩ ⟨a', c', m'⟩ h
  simp only [clsIdx, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e0 : (s.2.2.val : ℤ) + 4 * N * c = (s.2.2.val : ℤ) + 4 * N * c' := congrFun h1 0
  have e1 : -m = -m' := congrFun h1 1
  have : c = c' := mul_left_cancel₀ hN (by linarith)
  simp [h2, this, neg_inj.mp e1]

theorem classTerm_eq_of_dvd (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) (a : ℤ)
    (hd : (4 * (N : ℤ)) ∣ v 0 - (s.2.2.val : ℤ)) :
    classTerm N s z τ v a = kernelPoissonTerm N s z τ a ((v 0 - (s.2.2.val : ℤ)) / (4 * N)) (-(v 1)) := by
  unfold classTerm; rw [if_pos hd]

theorem classTerm_clsIdx (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (p : ℤ × ℤ × ℤ) :
    classTerm N s z τ (clsIdx N s p).1 (clsIdx N s p).2 = kernelPoissonTerm N s z τ p.1 p.2.1 p.2.2 := by
  have hN : (4 * (N : ℤ)) ≠ 0 := by have := NeZero.ne N; omega
  obtain ⟨a, c, m⟩ := p
  have h0 : (clsIdx N s (a, c, m)).1 0 = (s.2.2.val : ℤ) + 4 * N * c := rfl
  have h1 : (clsIdx N s (a, c, m)).1 1 = -m := rfl
  rw [classTerm_eq_of_dvd _ _ _ _ _ _ (by rw [h0]; exact ⟨c, by ring⟩), h0, h1]
  show kernelPoissonTerm N s z τ a _ (- -m) = _
  rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ hN, neg_neg]

theorem mem_range_clsIdx (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (q : (Fin 2 → ℤ) × ℤ)
    (hd : (4 * (N : ℤ)) ∣ q.1 0 - (s.2.2.val : ℤ)) : q ∈ Set.range (clsIdx N s) := by
  obtain ⟨d, hd⟩ := hd
  refine ⟨(q.2, d, -(q.1 1)), Prod.ext (funext fun i => ?_) rfl⟩
  fin_cases i
  · change (s.2.2.val : ℤ) + 4 * N * d = q.1 0
    linarith
  · change -(-(q.1 1)) = q.1 1
    simp

theorem classTerm_not_range (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ)
    (q : (Fin 2 → ℤ) × ℤ) (hq : q ∉ Set.range (clsIdx N s)) : classTerm N s z τ q.1 q.2 = 0 := by
  unfold classTerm
  rw [if_neg]
  exact fun hd => hq (mem_range_clsIdx N s q hd)

/-- (ii) the Poisson classes sum to the theta kernel. -/
theorem hasSum_classKernel (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    HasSum (fun v => classKernel N s z τ v) (thetaKernel N s z τ) := by
  obtain ⟨M0, hM0, hb⟩ := exists_dual_majorant N s |z.re| τ.re τ.im z.im τ.im_pos z.im_pos
  have hT : Summable (fun p : ℤ × ℤ × ℤ => kernelPoissonTerm N s z τ p.1 p.2.1 p.2.2) := by
    refine Summable.of_norm_bounded hM0 fun p => ?_
    rw [norm_kernelPoissonTerm]
    exact hb z.re le_rfl p.1 p.2.1 p.2.2
  have hF : HasSum (fun q : (Fin 2 → ℤ) × ℤ => classTerm N s z τ q.1 q.2) (∑' p : ℤ × ℤ × ℤ, kernelPoissonTerm N s z τ p.1 p.2.1 p.2.2) := by
    rw [← (clsIdx_injective N s).hasSum_iff (fun q hq => classTerm_not_range N s z τ q hq)]
    have : ((fun q : (Fin 2 → ℤ) × ℤ => classTerm N s z τ q.1 q.2) ∘ clsIdx N s) =
        fun p : ℤ × ℤ × ℤ => kernelPoissonTerm N s z τ p.1 p.2.1 p.2.2 := funext (classTerm_clsIdx N s z τ)
    rw [this]; exact hT.hasSum
  have hG := (hF.prod_fiberwise (fun v => (hF.summable.prod_factor v).hasSum)).mul_left ((z.im / 2 : ℝ) : ℂ)
  have hS : thetaKernel N s z τ = ((z.im / 2 : ℝ) : ℂ) * ∑' p : ℤ × ℤ × ℤ, kernelPoissonTerm N s z τ p.1 p.2.1 p.2.2 := by
    rw [kernel_poisson, hT.tsum_prod]
    congr 1
    refine tsum_congr fun a => ?_
    rw [(hT.prod_factor a).tsum_prod]
    rfl
  rw [hS]
  exact hG

/-- (iii-a) uniform summable majorant for the Poisson terms on `x ∈ [0,1]`. -/
theorem exists_classTerm_bound (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y) (τ : ℍ) :
    ∃ M : (Fin 2 → ℤ) × ℤ → ℝ, Summable M ∧ ∀ v a (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      ‖classTerm N s (zx y x) τ v a‖ ≤ M (v, a) := by
  have hN : (4 * (N : ℤ)) ≠ 0 := by have := NeZero.ne N; omega
  obtain ⟨M0, hM0, hb⟩ := exists_dual_majorant N s 1 τ.re τ.im y τ.im_pos hy
  let M : (Fin 2 → ℤ) × ℤ → ℝ := fun q =>
    if (4 * (N : ℤ)) ∣ q.1 0 - (s.2.2.val : ℤ) then
      M0 (q.2, (q.1 0 - (s.2.2.val : ℤ)) / (4 * N), -(q.1 1)) else 0
  have hcomp : M ∘ clsIdx N s = M0 := by
    funext ⟨a, c, m⟩
    have h0 : (clsIdx N s (a, c, m)).1 0 = (s.2.2.val : ℤ) + 4 * N * c := rfl
    have h1 : (clsIdx N s (a, c, m)).1 1 = -m := rfl
    simp only [Function.comp, M]
    rw [if_pos (by rw [h0]; exact ⟨c, by ring⟩), h0, h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hN, neg_neg]
    rfl
  refine ⟨M, ?_, ?_⟩
  · rw [← (clsIdx_injective N s).summable_iff (f := M)]
    · rw [hcomp]; exact hM0
    · intro q hq
      simp only [M]
      rw [if_neg]
      exact fun hd => hq (mem_range_clsIdx N s q hd)
  · intro v a x hx
    by_cases hd : (4 * (N : ℤ)) ∣ v 0 - (s.2.2.val : ℤ)
    · rw [classTerm_eq_of_dvd _ _ _ _ _ _ hd, norm_kernelPoissonTerm, zx_im hy, zx_re hy]
      have := hb x (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) a ((v 0 - (s.2.2.val : ℤ)) / (4 * N)) (-(v 1))
      exact this.trans (le_of_eq (if_pos hd).symm)
    · unfold classTerm
      rw [if_neg hd, norm_zero]
      exact le_of_eq (if_neg hd).symm

theorem continuous_classTerm (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y) (τ : ℍ)
    (v : Fin 2 → ℤ) (a : ℤ) : Continuous (fun x : ℝ => classTerm N s (zx y x) τ v a) := by
  unfold classTerm
  split_ifs
  · unfold kernelPoissonTerm
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zx_re hy, zx_im hy]
    fun_prop
  · exact continuous_const

theorem coeff_classKernel (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y) (τ : ℍ) :
    Summable (fun v => UnitIntervalFourier.coeff (fun x => classKernel N s (zx y x) τ v) 1) ∧
      UnitIntervalFourier.coeff (fun x => thetaKernel N s (zx y x) τ) 1 =
        ∑' v, UnitIntervalFourier.coeff (fun x => classKernel N s (zx y x) τ v) 1 := by
  obtain ⟨M, hM, hb⟩ := exists_classTerm_bound N s y hy τ
  have hMv : Summable (fun v => ∑' a, M (v, a)) := hM.prod
  have hMa : ∀ v, Summable (fun a => M (v, a)) := fun v => hM.prod_factor v
  have hbd : ∀ v (x : ℝ), x ∈ Icc (0 : ℝ) 1 → ‖classKernel N s (zx y x) τ v‖ ≤ (y / 2) * ∑' a, M (v, a) := by
    intro v x hx
    unfold classKernel
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [zx_im hy]; positivity), zx_im hy]
    gcongr
    exact tsum_of_norm_bounded (hMa v).hasSum (fun a => hb v a x hx)
  have hcont : ∀ v, ContinuousOn (fun x : ℝ => classKernel N s (zx y x) τ v) (Icc 0 1) := by
    intro v
    unfold classKernel
    simp_rw [zx_im hy]
    refine continuousOn_const.mul ?_
    refine continuousOn_tsum (u := fun a => M (v, a)) (fun a => (continuous_classTerm N s y hy τ v a).continuousOn)
      (hMa v) (fun a x hx => hb v a x hx)
  have hfun : (fun x => thetaKernel N s (zx y x) τ) = fun x => ∑' v, classKernel N s (zx y x) τ v :=
    funext fun x => (hasSum_classKernel N s _ τ).tsum_eq.symm
  refine ⟨UnitIntervalFourier.summable_coeff_of_bound _ 1 (fun v => (y / 2) * ∑' a, M (v, a))
    (hMv.mul_left _) (fun i x hx => hbd i x (Ico_subset_Icc_self hx)) hcont, ?_⟩
  rw [hfun]
  exact UnitIntervalFourier.coeff_tsum_of_bound _ 1 (fun v => (y / 2) * ∑' a, M (v, a))
    (hMv.mul_left _) (fun i x hx => hbd i x (Ico_subset_Icc_self hx)) hcont

theorem continuousOn_classKernel (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y) (τ : ℍ)
    (v : Fin 2 → ℤ) : ContinuousOn (fun x : ℝ => classKernel N s (zx y x) τ v) (Icc 0 1) := by
  obtain ⟨M, hM, hb⟩ := exists_classTerm_bound N s y hy τ
  have hMa : ∀ v, Summable (fun a => M (v, a)) := fun v => hM.prod_factor v
  unfold classKernel
  simp_rw [zx_im hy]
  refine continuousOn_const.mul ?_
  exact continuousOn_tsum (u := fun a => M (v, a)) (fun a => (continuous_classTerm N s y hy τ v a).continuousOn)
    (hMa v) (fun a x hx => hb v a x hx)

theorem integrableOn_classKernel (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y) (τ : ℍ)
    (v : Fin 2 → ℤ) : IntegrableOn (fun x : ℝ => classKernel N s (zx y x) τ v) (Ico 0 1) :=
  ((continuousOn_classKernel N s y hy τ v).integrableOn_Icc).mono_set Ico_subset_Icc_self

/-- **L1 (decomposition).**  `pairingCoeff = Σ'_{v ∈ ℤ²} Pcl v`, with the family summable.
Proof: (i) `projectU` is self-adjoint and fixes `G`, so the pairing with the projected kernel equals the pairing with the
unprojected `thetaKernel` (`Api.projectU_self_adjoint`, `projectU_mem`; `Knorm_eq`/`dilate_point` identify the kernel at the
half-source with `thetaKernel`); (ii) `kernel_poisson` and the bijection `(c,m) ↔ (v 0, v 1)` give
`thetaKernel = Σ'_v classKernel v` with absolute summability (`norm_poissonTerm`, `summable_poissonTerm`);
(iii) `UnitIntervalFourier.coeff_tsum` interchanges `coeff` and `Σ'_v`; finite sum over `r`. -/
theorem pairingCoeff_eq_tsum (F : ℍ → ℂ) (y : ℝ) (hy : 0 < y) (τ : ℍ) :
    Summable (fun v : Fin 2 → ℤ => Pcl (q * q) (shintaniVecU false F) y v τ) ∧
      pairingCoeff (q * q) (shintaniVecU false F) y τ =
        ∑' v : Fin 2 → ℤ, Pcl (q * q) (shintaniVecU false F) y v τ := by
  have hG : (fun r => shintaniVecU (q := q) false F r τ) ∈ FinitePermutationProjector.fixed (imageU (q * q)) :=
    projectU_mem (q * q) _
  have h := fun r => coeff_classKernel (q * q) r y hy τ
  have hs : ∀ r ∈ (Finset.univ : Finset (Residues (width (q * q)) (period (q * q)))), Summable (fun v : Fin 2 → ℤ =>
      star (shintaniVecU (q := q) false F r τ) *
        UnitIntervalFourier.coeff (fun x => classKernel (q * q) r (zx y x) τ v) 1) :=
    fun r _ => ((h r).1).mul_left _
  refine ⟨(summable_sum hs).mul_left _, ?_⟩
  rw [pairingCoeff_eq_theta _ _ y hy τ hG]
  simp_rw [(h _).2, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun r hr => (hs r hr)), ← tsum_mul_left]
  rfl

/-! ### The `T`-law of a Poisson term -/

lemma tPhase_eq_e (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (a c : ℤ) :
    TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r =
      e ((((r.1.val : ℝ) / (4 * N) + 2 * N * a) ^ 2 +
        ((r.2.2.val : ℝ) / 2 + 2 * N * c) * ((r.2.1.val : ℝ) / (2 * N)))) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  haveI : NeZero (2 * (width N) ^ 2) := ⟨by have := NeZero.ne (width N); positivity⟩
  rw [TernaryThetaRectangularVectorTranslation.tPhase_formula]
  apply TernaryThetaCosetTranslation.e_eq_of_integral_sub
  refine ⟨-((r.1.val : ℤ) * a + 4 * (N : ℤ) ^ 2 * a ^ 2 + (r.2.1.val : ℤ) * c), ?_⟩
  simp only [TernaryThetaRectangularCosetArithmetic.representative, width, period]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ZMod.cast_eq_val]
  push_cast
  field_simp
  ring

/-- The `τ ↦ τ + 1` law of a Poisson term: the class `m` at `τ + 1` is the class `m − 2C` at `τ`, times the residue phase. -/
lemma kernelPoissonTerm_translate (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (a c m : ℤ) :
    kernelPoissonTerm N r z (TernaryThetaCosetTranslation.translate τ) a c m =
      TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r *
        kernelPoissonTerm N r z τ a c (m - ((r.2.2.val : ℤ) + 4 * N * c)) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [tPhase_eq_e N r a c]
  have him : (TernaryThetaCosetTranslation.translate τ).im = τ.im := by
    simp [TernaryThetaCosetTranslation.translate]
  have hco : ((TernaryThetaCosetTranslation.translate τ : ℍ) : ℂ) = (τ : ℂ) + 1 := rfl
  unfold kernelPoissonTerm TernaryThetaCosetTranslation.e
  rw [him, hco]
  simp only [← Complex.exp_add]
  have key : ∀ x y : ℂ, x = y → Complex.exp x = Complex.exp y := fun x y h => by rw [h]
  apply key
  push_cast
  field_simp
  ring

lemma vecMul_T (v : Fin 2 → ℤ) :
    v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) = ![v 0, v 0 + v 1] := by
  ext i
  fin_cases i <;> simp [ModularGroup.T, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma classTerm_translate (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) (a : ℤ) :
    classTerm N r z (TernaryThetaCosetTranslation.translate τ) v a =
      TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r *
        classTerm N r z τ (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) a := by
  rw [vecMul_T]
  unfold classTerm
  by_cases h : (4 * (N : ℤ)) ∣ v 0 - (r.2.2.val : ℤ)
  · have h4 : (4 * (N : ℤ)) * ((v 0 - (r.2.2.val : ℤ)) / (4 * N)) = v 0 - (r.2.2.val : ℤ) :=
      Int.mul_ediv_cancel' h
    have hm : -(v 0 + v 1) = -v 1 - ((r.2.2.val : ℤ) + 4 * N * ((v 0 - (r.2.2.val : ℤ)) / (4 * N))) := by
      linarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h, ↓reduceIte]
    rw [kernelPoissonTerm_translate, hm]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h, ↓reduceIte, mul_zero]

lemma classKernel_translate (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) :
    classKernel N r z (TernaryThetaCosetTranslation.translate τ) v =
      TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r *
        classKernel N r z τ (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) := by
  unfold classKernel
  simp_rw [classTerm_translate, tsum_mul_left]
  ring

lemma tPhase_norm (N : ℕ) (r : Residues (width N) (period N)) :
    star (TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r) *
      TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r = 1 := by
  rw [TernaryThetaRectangularVectorTranslation.tPhase_formula, Complex.star_def, Complex.conj_mul',
    TernaryThetaCosetTranslation.e, Complex.norm_exp_ofReal_mul_I]
  simp

/-- **L2 (`T`-law per class).**  From `shintaniVecU_T` and the explicit `τ`-dependence of a Poisson term
(`Cτ − k ↦ Cτ − (k − C)`: the class `v ↦ v T = (v 0, v 0 + v 1)`; the residue phase `e(A²)` cancels the `T`-phase of `G_r`). -/
theorem Pcl_T (F : ℍ → ℂ) (y : ℝ) (hy : 0 < y) (v : Fin 2 → ℤ) (τ : ℍ) :
    Pcl (q * q) (shintaniVecU false F) y v (ModularGroup.T • τ) =
      Pcl (q * q) (shintaniVecU false F) y (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  have hT : ModularGroup.T • τ = TernaryThetaCosetTranslation.translate τ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_T_smul]
    simp [TernaryThetaCosetTranslation.translate, add_comm]
  have him : (TernaryThetaCosetTranslation.translate τ).im = τ.im := by
    simp [TernaryThetaCosetTranslation.translate]
  unfold Pcl
  rw [hT]
  have hew : AffineCompactAdjoint.evenWeight (TernaryThetaCosetTranslation.translate τ) =
      AffineCompactAdjoint.evenWeight τ := by
    simp [AffineCompactAdjoint.evenWeight, him]
  rw [hew]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hG := shintaniVecU_T (q := q) false F r τ
  have hG' : shintaniVecU (q := q) false F r (TernaryThetaCosetTranslation.translate τ) =
      TernaryThetaRectangularVectorTranslation.tPhase _ _ r * shintaniVecU (q := q) false F r τ := hG
  rw [hG']
  simp_rw [classKernel_translate]
  have hc : UnitIntervalFourier.coeff (fun x => TernaryThetaRectangularVectorTranslation.tPhase (width (q * q))
      (period (q * q)) r * classKernel (q * q) r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ
        (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ))) 1 =
      TernaryThetaRectangularVectorTranslation.tPhase (width (q * q)) (period (q * q)) r *
        UnitIntervalFourier.coeff (fun x => classKernel (q * q) r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ
        (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ))) 1 := by
    unfold UnitIntervalFourier.coeff
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x; ring
  rw [hc, star_mul']
  linear_combination (star (shintaniVecU (q := q) false F r τ) *
    UnitIntervalFourier.coeff (fun x => classKernel (q * q) r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ
        (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ))) 1) * tPhase_norm (q * q) r

/-! ### Evenness: auxiliary lemmas for `Pcl_neg` -/

theorem gaussian_neg' (z τ : ℍ) (w : Fin 3 → ℝ) :
    TernaryThetaSchwartz.gaussian z τ (-w) = TernaryThetaSchwartz.gaussian z τ w := by
  rw [TernaryThetaSchwartz.gaussian_apply, TernaryThetaSchwartz.gaussian_apply]
  have h1 : TernaryTraceZero.quadratic (-w) = TernaryTraceZero.quadratic w := by
    simp [TernaryTraceZero.quadratic]
  have h2 : TernaryThetaMajorant.majorant z (-w) = TernaryThetaMajorant.majorant z w := by
    have : TernaryTraceZero.conjugate z.toSL2R⁻¹ (-w) = -TernaryTraceZero.conjugate z.toSL2R⁻¹ w := by
      funext i; fin_cases i <;> simp [TernaryTraceZero.conjugate] <;> ring
    simp [TernaryThetaMajorant.majorant, this, TernaryThetaMajorant.base]
  simp only [TernaryThetaPartialDerivatives.scalarTerm, TernaryThetaPartialDerivatives.uFactor,
    TernaryThetaPartialDerivatives.vFactor, h1, h2]

/-- Negation of residues is an involutive permutation. -/
abbrev negPerm (N : ℕ) : Equiv.Perm (Residues (width N) (period N)) := Equiv.neg _

theorem evenKernel_normalized_neg (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (z τ : ℍ) :
    TernaryThetaRectangularEvenKernel.normalized M N (-r) z τ =
      TernaryThetaRectangularEvenKernel.normalized M N r z τ := by
  unfold TernaryThetaRectangularEvenKernel.normalized TernaryThetaRectangularEvenKernel.raw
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
  rw [← e.tsum_eq]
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
  unfold TernaryThetaRectangularEvenKernel.term
  rw [hp, gaussian_neg']

theorem project_comp_perm {R : Type*} [Fintype R] (H : Subgroup (Equiv.Perm R)) (ν : Equiv.Perm R)
    (hν : ∀ h ∈ H, ν * h = h * ν) (U : R → ℂ) (r : R) :
    FinitePermutationProjector.project H (fun s => U (ν s)) r =
      FinitePermutationProjector.project H U (ν r) := by
  unfold FinitePermutationProjector.project
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  have := congrArg (fun p : Equiv.Perm R => p r) (hν h.val h.2)
  simpa using congrArg U this

theorem act_neg (N : ℕ) [NeZero N] (g : CongruenceSubgroup.Gamma0 N)
    (r : Residues (width N) (period N)) :
    TernaryThetaAffineSourceAction.act g (-r) = -TernaryThetaAffineSourceAction.act g r := by
  have h1 : -r = TernaryThetaRectangularDiscriminant.residue (width N) (period N)
      (-TernaryThetaRectangularCosetArithmetic.representative (width N) (period N) r) := by
    rw [map_neg, TernaryThetaRectangularCosetArithmetic.residue_representative]
  have h2 : TernaryThetaAffineSourceDual.action g
      (-TernaryThetaRectangularCosetArithmetic.representative (width N) (period N) r) =
      -TernaryThetaAffineSourceDual.action g
        (TernaryThetaRectangularCosetArithmetic.representative (width N) (period N) r) := by
    funext i; fin_cases i <;> simp [TernaryThetaAffineSourceDual.action] <;> ring
  rw [h1, TernaryThetaAffineSourceAction.act_residue, h2, map_neg]
  rfl

theorem negPerm_commute_image (N : ℕ) [NeZero N] :
    ∀ h ∈ TernaryThetaAffineSourceSpace.image N, negPerm N * h = h * negPerm N := by
  rintro h ⟨g, rfl⟩
  refine Equiv.ext fun r => ?_
  simp [negPerm, TernaryThetaAffineSourceAction.representation, TernaryThetaAffineSourceAction.perm,
    act_neg]

theorem negPerm_commute_imageU (N : ℕ) [NeZero N] :
    ∀ h ∈ imageU N, negPerm N * h = h * negPerm N := by
  intro h hh
  have : imageU N ≤ Subgroup.centralizer {negPerm N} := by
    unfold imageU
    rw [Subgroup.closure_le]
    rintro _ (⟨g, rfl⟩ | ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro k hk
      rw [Set.mem_singleton_iff] at hk
      subst hk
      exact negPerm_commute_image N _ ⟨g, rfl⟩
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro k hk
      rw [Set.mem_singleton_iff] at hk
      subst hk
      refine Equiv.ext fun r => ?_
      obtain ⟨r₀, r₁, r₂⟩ := r
      simp [negPerm, unitAct]
  have := Subgroup.mem_centralizer_iff.1 (this hh) (negPerm N) rfl
  exact this

theorem shintaniVec_neg (F : ℍ → ℂ) (r : VecIndex q) (τ : ℍ) :
    shintaniVec (q := q) false F (-r) τ = shintaniVec (q := q) false F r τ := by
  have hk : ∀ z : ℍ, TernaryThetaAffineProjectedKernels.even (q * q) (-r) z τ =
      TernaryThetaAffineProjectedKernels.even (q * q) r z τ := by
    intro z
    unfold TernaryThetaAffineProjectedKernels.even TernaryThetaAffineSourceSpace.project
    have key := project_comp_perm (TernaryThetaAffineSourceSpace.image (q * q)) (negPerm (q * q))
      (negPerm_commute_image (q * q))
      (fun s => TernaryThetaRectangularEvenKernel.normalized (width (q * q)) (period (q * q)) s
        (TernaryThetaSelectedDilation.halfSource z) τ) r
    have e : (fun s => TernaryThetaRectangularEvenKernel.normalized (width (q * q)) (period (q * q))
        (negPerm (q * q) s) (TernaryThetaSelectedDilation.halfSource z) τ) =
        fun s => TernaryThetaRectangularEvenKernel.normalized (width (q * q)) (period (q * q)) s
          (TernaryThetaSelectedDilation.halfSource z) τ :=
      funext fun s => evenKernel_normalized_neg _ _ _ _ _
    rw [e] at key
    exact key.symm
  simp only [shintaniVec, TernaryThetaAffineProjectedLifts.even, hk]

/-- The even lift is even in the residue: `G(−r) = G(r)` (the Shintani kernel is even in `V`). -/
theorem shintaniVecU_neg (F : ℍ → ℂ) (r : VecIndex q) (τ : ℍ) :
    shintaniVecU (q := q) false F (-r) τ = shintaniVecU (q := q) false F r τ := by
  unfold shintaniVecU projectU
  have key := project_comp_perm (imageU (q * q)) (negPerm (q * q)) (negPerm_commute_imageU (q * q))
    (fun s => shintaniVec (q := q) false F s τ) r
  have e : (fun s => shintaniVec (q := q) false F (negPerm (q * q) s) τ) =
      fun s => shintaniVec (q := q) false F s τ := funext fun s => shintaniVec_neg F s τ
  rw [e] at key
  exact key.symm

/-- **L3 (`S`-law per class; main new leaf).**  From `G(Sτ) = sFactor · S G(τ)` (`shintaniVecU_S`) and unitarity of `S`: move
`S*` onto the class-`v` kernel vector; the claim reduces to the finite Fourier (Gauss sum, Poisson in the `A`-variable)
identity `S*(Θ^{v}(·, Sτ)) = conj(sFactor)⁻¹ · Θ^{v S}(·, τ)` on the residue vector — a one-`γ` computation, not the general `ρ(γ)`.
(`v S = (v 1, −v 0)`.) -/
theorem Pcl_S {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (y : ℝ) (hy : 0 < y) (v : Fin 2 → ℤ) (τ : ℍ) :
    Pcl (q * q) (shintaniVecU false F) y v (ModularGroup.S • τ) =
      Pcl (q * q) (shintaniVecU false F) y (v ᵥ* (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  set N := q * q with hN
  set sF := TernaryThetaRectangularEvenPoisson.normalizedSFactor (width N) (period N) τ with hsF
  have hvS : v ᵥ* (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) = ![v 1, -v 0] := by
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.S]
  rw [hvS, ← TernaryThetaFourierInversion.inverted_eq_S]
  have hcont := hF.1.continuous
  have hd := hF.1.2.2.1
  set G : Residues (width N) (period N) → ℂ := fun s => shintaniVecU (q := q) false F s τ with hG
  have hGS : ∀ r, shintaniVecU (q := q) false F r (TernaryThetaFourierInversion.inverted τ) =
      sF * TernaryThetaRectangularVectorIsometry.transform (width N) (period N) G r := fun r =>
    shintaniVecU_S false hcont hd r τ
  set c : Residues (width N) (period N) → ℂ := fun s =>
    UnitIntervalFourier.coeff (fun x => classKernel N s (zx y x) τ ![v 1, -v 0]) 1 with hc
  have hcoef : ∀ r, UnitIntervalFourier.coeff
      (fun x => classKernel N r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) (TernaryThetaFourierInversion.inverted τ) v) 1 =
      sF * ∑ t, star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t) * c t := by
    intro r
    have h1 : (fun x => classKernel N r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) (TernaryThetaFourierInversion.inverted τ) v) =
        fun x => sF * ∑ t, star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t) *
          classKernel N t (zx y x) τ ![v 1, -v 0] := funext fun x => classKernel_inverted N r (zx y x) τ v
    rw [h1]
    have := coeff_fsum (Finset.univ : Finset (Residues (width N) (period N)))
      (fun t => star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t))
      (fun t x => classKernel N t (zx y x) τ ![v 1, -v 0]) (fun t => integrableOn_classKernel N t y hy τ _) 1
    have h2 := coeff_const_mul' (fun x => ∑ t, star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t) *
          classKernel N t (zx y x) τ ![v 1, -v 0]) sF 1
    rw [coeff_const_mul', this]
  have hnorm : ‖sF * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ)‖ ^ 2 = ‖(τ : ℂ)‖ := by
    have h0 : POS.Equiv.sFactor N false τ = sF := rfl
    have := congrArg norm (POS.Equiv.sFactor_even_sq N τ)
    rw [h0] at this
    simpa [norm_pow] using this
  have hsc : (AffineCompactAdjoint.evenWeight (TernaryThetaFourierInversion.inverted τ) : ℂ) *
      (star sF * sF * (2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2)) =
      (AffineCompactAdjoint.evenWeight τ : ℂ) := by
    have hρ : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr τ.ne_zero
    have h1 : star sF * sF = ((‖sF‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have h2 : (2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2) =
        ((TernaryThetaAffineSourceUnitary.normalizer N ^ 2 : ℝ) : ℂ) := by
      rw [TernaryThetaAffineSourceUnitary.normalizer_sq]; push_cast; ring
    have h3 : ‖sF‖ ^ 2 * TernaryThetaAffineSourceUnitary.normalizer N ^ 2 = ‖(τ : ℂ)‖ := by
      rw [← hnorm, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg
        (TernaryThetaAffineSourceUnitary.normalizer_pos N).le]
    have h4 : AffineCompactAdjoint.evenWeight (TernaryThetaFourierInversion.inverted τ) * ‖(τ : ℂ)‖ =
        AffineCompactAdjoint.evenWeight τ := by
      unfold AffineCompactAdjoint.evenWeight
      rw [POS.Equiv.sqrt_im_inverted]; field_simp
    rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h3, h4]
  have hGeven : ∀ s, G (-s) = G s := fun s => shintaniVecU_neg F s τ
  unfold Pcl
  have key : ∑ r, star (shintaniVecU (q := q) false F r (TernaryThetaFourierInversion.inverted τ)) *
      UnitIntervalFourier.coeff
        (fun x => classKernel N r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) (TernaryThetaFourierInversion.inverted τ) v) 1 =
      (star sF * sF) * ((2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2) * ∑ s, star (G s) * c s) := by
    calc _ = ∑ r, star (sF * TernaryThetaRectangularVectorIsometry.transform (width N) (period N) G r) *
          (sF * ∑ t, star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t) * c t) :=
          Finset.sum_congr rfl (fun r _ => by rw [hGS r, hcoef r])
      _ = (star sF * sF) * ∑ r, star (TernaryThetaRectangularVectorIsometry.transform (width N) (period N) G r) *
          (∑ t, star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r t) * c t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [star_mul']; ring
      _ = _ := by
          rw [sum_star_transform_mul]
          congr 2
          exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun s => by simp [hGeven])
  rw [key, ← hsc]
  ring

theorem exists_neg_val (n : ℕ) [NeZero n] (x : ZMod n) : ∃ k : ℤ, ((-x).val : ℤ) = n * k - x.val := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · refine ⟨1, ?_⟩
    rw [ZMod.neg_val, if_neg hx]
    have := (ZMod.val_lt x).le
    push_cast [this]
    ring

instance (N : ℕ) [NeZero N] : NeZero (2 * (width N) ^ 2) := ⟨by simp [width]; exact NeZero.ne N⟩
instance (N : ℕ) [NeZero N] : NeZero (period N) := ⟨by simp [period]; exact NeZero.ne N⟩

theorem kernelPoissonTerm_neg (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (a c m : ℤ)
    (k0 k1 k2 : ℤ) (h0 : ((-s.1).val : ℤ) = (2 * (width N) ^ 2 : ℕ) * k0 - s.1.val)
    (h1 : ((-s.2.1).val : ℤ) = (period N : ℕ) * k1 - s.2.1.val)
    (h2 : ((-s.2.2).val : ℤ) = (period N : ℕ) * k2 - s.2.2.val) :
    kernelPoissonTerm N (-s) z τ (-a - k0) (-c - k2) (-m) = kernelPoissonTerm N s z τ a c m := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have r0 : (((-s.1).val : ℕ) : ℝ) = 8 * N ^ 2 * k0 - s.1.val := by
    have := congrArg (Int.cast : ℤ → ℝ) h0; simp [width] at this ⊢; linarith
  have r1 : (((-s.2.1).val : ℕ) : ℝ) = 4 * N * k1 - s.2.1.val := by
    have := congrArg (Int.cast : ℤ → ℝ) h1; simp [period] at this ⊢; linarith
  have r2 : (((-s.2.2).val : ℕ) : ℝ) = 4 * N * k2 - s.2.2.val := by
    have := congrArg (Int.cast : ℤ → ℝ) h2; simp [period] at this ⊢; linarith
  have c0 : (((-s.1).val : ℕ) : ℂ) = 8 * N ^ 2 * k0 - s.1.val := by
    have := congrArg (Int.cast : ℤ → ℂ) h0; simp [width] at this ⊢; linear_combination this
  have c2 : (((-s.2.2).val : ℕ) : ℂ) = 4 * N * k2 - s.2.2.val := by
    have := congrArg (Int.cast : ℤ → ℂ) h2; simp [period] at this ⊢; linear_combination this
  have hAR : (((-s.1).val : ℕ) : ℝ) / (4 * N) + 2 * N * ((-a - k0 : ℤ) : ℝ) =
      -((s.1.val : ℝ) / (4 * N) + 2 * N * (a : ℝ)) := by
    rw [r0]; push_cast; field_simp; ring
  have hAC : (((-s.1).val : ℕ) : ℂ) / (4 * N) + 2 * N * ((-a - k0 : ℤ) : ℂ) =
      -((s.1.val : ℂ) / (4 * N) + 2 * N * (a : ℂ)) := by
    rw [c0]; push_cast; field_simp; ring
  have hCC : (((-s.2.2).val : ℕ) : ℂ) / 2 + 2 * N * ((-c - k2 : ℤ) : ℂ) =
      -((s.2.2.val : ℂ) / 2 + 2 * N * (c : ℂ)) := by
    rw [c2]; push_cast; ring
  unfold kernelPoissonTerm
  simp only [Prod.fst_neg, Prod.snd_neg]
  rw [hAR, hAC, hCC]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_
  · have : (((-m : ℤ) : ℝ) / 2 * ((((-s.2.1).val : ℕ) : ℝ) / (2 * N)) : ℝ) =
        ((m : ℝ) / 2 * ((s.2.1.val : ℝ) / (2 * N)) : ℝ) + ((-m * k1 : ℤ) : ℝ) := by
      rw [r1]; push_cast; field_simp; ring
    rw [this]
    push_cast
    rw [mul_add, Complex.exp_add]
    have := Complex.exp_int_mul_two_pi_mul_I (-m * k1)
    push_cast at this
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-(m : ℂ) * k1 : ℂ)) = (-(m : ℂ) * k1) * (2 * Real.pi * Complex.I) by ring, this, mul_one]
  all_goals (congr 1; push_cast; ring)

theorem classKernel_neg (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ)
    (v : Fin 2 → ℤ) : classKernel N (-r) z τ (-v) = classKernel N r z τ v := by
  unfold classKernel
  congr 1
  obtain ⟨k0, h0⟩ := exists_neg_val (2 * (width N) ^ 2) r.1
  obtain ⟨k1, h1⟩ := exists_neg_val (period N) r.2.1
  obtain ⟨k2, h2⟩ := exists_neg_val (period N) r.2.2
  let e : ℤ ≃ ℤ := ⟨fun a => -a - k0, fun a => -a - k0, fun a => by simp, fun a => by simp⟩
  rw [← e.tsum_eq (classTerm N (-r) z τ (-v))]
  refine tsum_congr fun a => ?_
  have hp : ((period N : ℕ) : ℤ) = 4 * N := by simp [period]
  unfold classTerm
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
    exact kernelPoissonTerm_neg N r z τ a c (-(v 1)) k0 k1 k2 h0 h1 h2
  · have hd' : ¬ (4 * (N : ℤ)) ∣ (-v) 0 - (((-r).2.2.val : ℕ) : ℤ) := by
      intro h
      apply hd
      simp only [Prod.snd_neg, Pi.neg_apply] at h
      rw [h2, hp] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨-c - k2, by linarith⟩
    rw [if_neg hd, if_neg hd']

theorem Pcl_neg_aux (F : ℍ → ℂ) (y : ℝ) (hy : 0 < y) (v : Fin 2 → ℤ) (τ : ℍ) :
    Pcl (q * q) (shintaniVecU false F) y (-v) τ = Pcl (q * q) (shintaniVecU false F) y v τ := by
  unfold Pcl
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Residues (width (q * q)) (period (q * q))))]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Equiv.neg_apply]
  rw [shintaniVecU_neg]
  congr 2
  funext x
  exact classKernel_neg _ r _ _ v

/-- **L7 (evenness).**  `Pcl (−v) = Pcl v`: the term `(r, a, c, m)` equals the term `(−r, −a, −c, −m)` and
`G(−r) = G(r)` for the even lift. -/
theorem Pcl_neg (F : ℍ → ℂ) (y : ℝ) (hy : 0 < y) (v : Fin 2 → ℤ) (τ : ℍ) :
    Pcl (q * q) (shintaniVecU false F) y (-v) τ = Pcl (q * q) (shintaniVecU false F) y v τ := by
  exact Pcl_neg_aux F y hy v τ

/-! ### L5 helper lemmas (zero modes) -/

/-- Evenness of the projected even lift in the residue: `G(−r) = G(r)` (needed by `Pcl_zero_mode`, `Pcl_neg`). -/
theorem shintaniVecU_neg_residue (F : ℍ → ℂ) (r : Residues (width (q * q)) (period (q * q))) (τ : ℍ) :
    shintaniVecU (q := q) false F (-r) τ = shintaniVecU (q := q) false F r τ :=
  shintaniVecU_neg F r τ

theorem width_sq_eq (N : ℕ) : 2 * (width N) ^ 2 = 8 * N ^ 2 := by
  simp only [width]; ring

/-- The solutions of `(−n)·(r₀/4N + 2Na) = 1`: `n ∣ 4N`, `a = −1`, `r₀ = −(4N/n)`. -/
theorem sel_cond {N : ℕ} [NeZero N] {n : ℕ} (hn : 0 < n) (r₀ : ZMod (2 * (width N) ^ 2)) (a : ℤ)
    (h : (-(n : ℝ)) * ((r₀.val : ℝ) / (4 * (N : ℝ)) + 2 * (N : ℝ) * a) = 1) :
    n ∣ 4 * N ∧ a = -1 ∧ r₀ = -((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN' : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  haveI : NeZero (2 * (width N) ^ 2) := ⟨by have := NeZero.ne N; rw [width_sq_eq]; positivity⟩
  have hk : r₀.val < 8 * N ^ 2 := by rw [← width_sq_eq]; exact ZMod.val_lt r₀
  have h1 : (n : ℤ) * ((r₀.val : ℤ) + 8 * (N : ℤ) ^ 2 * a) = -(4 * N) := by
    have : (n : ℝ) * ((r₀.val : ℝ) + 8 * (N : ℝ) ^ 2 * a) = -(4 * N) := by
      field_simp at h; linarith
    exact_mod_cast this
  have hdvd : (n : ℤ) ∣ 4 * N := by
    refine ⟨-((r₀.val : ℤ) + 8 * (N : ℤ) ^ 2 * a), ?_⟩; linarith
  have hdvd' : n ∣ 4 * N := by exact_mod_cast hdvd
  obtain ⟨d, hd⟩ := hdvd'
  have hdn : 4 * N / n = d := by rw [hd]; exact Nat.mul_div_cancel_left d hn
  have h2 : (r₀.val : ℤ) + 8 * (N : ℤ) ^ 2 * a = -d := by
    have : (n : ℤ) * ((r₀.val : ℤ) + 8 * (N : ℤ) ^ 2 * a) = (n : ℤ) * (-d) := by
      rw [h1]; have : ((4 * N : ℕ) : ℤ) = n * d := by rw [hd]; push_cast; ring
      push_cast at this; linarith
    exact mul_left_cancel₀ (by exact_mod_cast hn.ne') this
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; omega
    · exact h0
  have hdle : d ≤ 4 * N := by
    have : n * d ≤ n * (4 * N) := by rw [← hd]; exact Nat.le_mul_of_pos_left _ hn
    nlinarith
  have hkZ : (r₀.val : ℤ) < 8 * (N : ℤ) ^ 2 := by exact_mod_cast hk
  have hNN : (N : ℤ) ≤ (N : ℤ) ^ 2 := by nlinarith [(by exact_mod_cast hN' : (1 : ℤ) ≤ N)]
  have ha : a = -1 := by
    have hdZ : (d : ℤ) ≤ 4 * N := by exact_mod_cast hdle
    have hdZ1 : (1 : ℤ) ≤ d := by exact_mod_cast hd1
    have hk0 : (0 : ℤ) ≤ r₀.val := by positivity
    have hN2 : (0 : ℤ) < (N : ℤ) ^ 2 := by positivity
    rcases lt_trichotomy a (-1) with h3 | h3 | h3
    · exfalso; nlinarith
    · exact h3
    · exfalso; nlinarith
  subst ha
  refine ⟨⟨d, hd⟩, rfl, ?_⟩
  rw [hdn]
  have hk' : r₀.val = 8 * N ^ 2 - d := by
    have hle : d ≤ 8 * N ^ 2 := by nlinarith
    have : (r₀.val : ℤ) = ((8 * N ^ 2 - d : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]; push_cast; linarith
    exact_mod_cast this
  rw [← ZMod.natCast_zmod_val r₀, hk']
  have hle : d ≤ 8 * N ^ 2 := by nlinarith
  rw [Nat.cast_sub hle, ← width_sq_eq]
  simp

theorem classTerm_zero_row_of_eq {N : ℕ} [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (n : ℕ) (a : ℤ)
    (h : r.2.2 = 0) :
    classTerm N r z τ ![0, (n : ℤ)] a = kernelPoissonTerm N r z τ a 0 (-(n : ℤ)) := by
  simp [classTerm, h]

theorem classTerm_zero_row_of_ne {N : ℕ} [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (n : ℕ) (a : ℤ)
    (h : r.2.2 ≠ 0) : classTerm N r z τ ![0, (n : ℤ)] a = 0 := by
  unfold classTerm
  rw [if_neg]
  intro hd
  have hlt : r.2.2.val < 4 * N := ZMod.val_lt r.2.2
  have hpos : 0 < r.2.2.val := Nat.pos_of_ne_zero (fun h0 => h ((ZMod.val_eq_zero _).mp h0))
  have hd' : (4 * (N : ℤ)) ∣ (r.2.2.val : ℤ) := by simpa using hd
  have := Int.le_of_dvd (by exact_mod_cast hpos) hd'
  have h2 : (r.2.2.val : ℤ) < 4 * N := by exact_mod_cast hlt
  omega

theorem val_neg_div {N : ℕ} [NeZero N] {n : ℕ} (hn : n ∣ 4 * N) (hn0 : 0 < n) :
    (-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2))).val = 8 * N ^ 2 - 4 * N / n := by
  haveI : NeZero (2 * (width N) ^ 2) := ⟨by have := NeZero.ne N; rw [width_sq_eq]; positivity⟩
  have hN' : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hd1 : 0 < 4 * N / n := Nat.div_pos (Nat.le_of_dvd (by omega) hn) hn0
  have hdle : 4 * N / n ≤ 4 * N := Nat.div_le_self _ _
  have hlt : 4 * N / n < 2 * (width N) ^ 2 := by rw [width_sq_eq]; nlinarith
  have hne : ((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd hd1 h0) (by omega)
  haveI : NeZero ((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)) := ⟨hne⟩
  rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt hlt, width_sq_eq]

theorem sel_cond_true {N : ℕ} [NeZero N] {n : ℕ} (hn : n ∣ 4 * N) (hn0 : 0 < n) :
    (-(n : ℝ)) * ((((-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2))).val : ℕ) : ℝ) / (4 * (N : ℝ)) +
      2 * (N : ℝ) * (((-1 : ℤ)) : ℝ)) = 1 := by
  have hN' : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdle : 4 * N / n ≤ 4 * N := Nat.div_le_self _ _
  have hle : 4 * N / n ≤ 8 * N ^ 2 := by nlinarith
  rw [val_neg_div hn hn0, Nat.cast_sub hle]
  have hd : ((4 * N / n : ℕ) : ℝ) = 4 * N / n := by
    rw [Nat.cast_div hn (by exact_mod_cast hn0.ne')]; push_cast; ring
  rw [hd]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN'.ne'
  push_cast
  field_simp
  ring

theorem kpt_zero_mode {N : ℕ} [NeZero N] {n : ℕ} (hn : n ∣ 4 * N) (hn0 : 0 < n) (j : ZMod (period N)) {y : ℝ}
    (hy : 0 < y) (τ : ℍ) :
    kernelPoissonTerm N (-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)), j, 0) (zx y 0) τ (-1) 0 (-(n : ℤ)) =
      e (-((n : ℝ) * (j.val : ℝ) / (4 * N))) * Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / (n : ℂ) ^ 2) *
        ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * y ^ 2 / (4 * τ.im)) : ℝ) : ℂ) := by
  have hN' : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdle : 4 * N / n ≤ 4 * N := Nat.div_le_self _ _
  have hle : 4 * N / n ≤ 8 * N ^ 2 := by nlinarith
  have hd : ((4 * N / n : ℕ) : ℝ) = 4 * N / n := by
    rw [Nat.cast_div hn (by exact_mod_cast hn0.ne')]; push_cast; ring
  have hv : (((-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2))).val : ℕ) : ℝ) = 8 * N ^ 2 - 4 * N / n := by
    rw [val_neg_div hn hn0, Nat.cast_sub hle, hd]; push_cast; ring
  have hvC : (((-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2))).val : ℕ) : ℂ) = 8 * N ^ 2 - 4 * N / n := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hv
  simp only [kernelPoissonTerm, zx_re hy, zx_im hy]
  unfold e
  rw [Complex.ofReal_exp]
  simp only [← Complex.exp_add]
  congr 1
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hτ : (τ.im : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
  push_cast [ZMod.val_zero]
  rw [hvC]
  field_simp
  ring

theorem e_neg_val_neg {N : ℕ} [NeZero N] (n : ℕ) (j : ZMod (period N)) :
    e (-((n : ℝ) * ((-j).val : ℝ) / (4 * N))) = e ((n : ℝ) * (j.val : ℝ) / (4 * N)) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h0 : ((((-j).val + j.val : ℕ)) : ZMod (period N)) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  rw [ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨t, ht⟩ := h0
  have ht' : ((-j).val : ℝ) + j.val = 4 * N * t := by
    have : (((-j).val + j.val : ℕ) : ℝ) = ((period N * t : ℕ) : ℝ) := by rw [ht]
    simpa [period] using this
  refine TernaryThetaCosetTranslation.e_eq_of_integral_sub ⟨-(n * t : ℤ), ?_⟩
  push_cast
  field_simp
  linear_combination (-(n : ℝ)) * ht'

theorem sum_zero_row_zero {N : ℕ} [NeZero N] {n : ℕ} (hn0 : 0 < n) (r : Residues (width N) (period N)) (z τ : ℍ)
    (hr : ¬ (n ∣ 4 * N ∧ r.2.2 = 0 ∧ r.1 = -((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)))) :
    ∑' a : ℤ, (if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * (N : ℝ)) + 2 * (N : ℝ) * a) = 1 then
      classTerm N r z τ ![0, (n : ℤ)] a else 0) = 0 := by
  refine (tsum_congr fun a => ?_).trans tsum_zero
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := sel_cond hn0 r.1 a h
    by_cases h4 : r.2.2 = 0
    · exact absurd ⟨h1, h4, h3⟩ hr
    · exact classTerm_zero_row_of_ne r z τ n a h4
  · rfl

theorem sum_zero_row_val {N : ℕ} [NeZero N] {n : ℕ} (hn : n ∣ 4 * N) (hn0 : 0 < n) (j : ZMod (period N)) (z τ : ℍ) :
    ∑' a : ℤ, (if (-(n : ℝ)) * (((((-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)), j, 0) :
        Residues (width N) (period N)).1.val : ℕ) : ℝ) / (4 * (N : ℝ)) + 2 * (N : ℝ) * a) = 1 then
      classTerm N (-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)), j, 0) z τ ![0, (n : ℤ)] a else 0) =
      kernelPoissonTerm N (-((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2)), j, 0) z τ (-1) 0 (-(n : ℤ)) := by
  rw [tsum_eq_single (-1)]
  · rw [if_pos (sel_cond_true hn hn0)]
    exact classTerm_zero_row_of_eq _ z τ n _ rfl
  · intro a ha
    rw [if_neg]
    intro h
    exact ha (sel_cond hn0 _ a h).2.1

/-! ### Frequency selection: periodicity in `x` and averaging over `4N` periods -/

lemma Tinv_entries : ((ModularGroup.T⁻¹ : SL(2, ℤ)) 0 0 = 1) ∧ ((ModularGroup.T⁻¹ : SL(2, ℤ)) 0 1 = -1) ∧
    ((ModularGroup.T⁻¹ : SL(2, ℤ)) 1 0 = 0) ∧ ((ModularGroup.T⁻¹ : SL(2, ℤ)) 1 1 = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [ModularGroup.coe_T_inv]

/-- The element `T⁻¹ ∈ Γ₀(N)`. -/
def gTinv (N : ℕ) : CongruenceSubgroup.Gamma0 N :=
  ⟨ModularGroup.T⁻¹, by
    rw [CongruenceSubgroup.Gamma0_mem]; rw [Tinv_entries.2.2.1]; simp⟩

lemma act_gTinv_row0 {N : ℕ} [NeZero N] (r : Residues (width N) (period N)) (h : r.2.2 = 0) :
    TernaryThetaAffineSourceAction.act (gTinv N) r =
      (r.1, r.2.1 + ((r.1.val : ℕ) : ZMod (period N)), 0) := by
  have g00 : (gTinv N).val 0 0 = 1 := Tinv_entries.1
  have g01 : (gTinv N).val 0 1 = -1 := Tinv_entries.2.1
  have g10 : (gTinv N).val 1 0 = 0 := Tinv_entries.2.2.1
  have g11 : (gTinv N).val 1 1 = 1 := Tinv_entries.2.2.2
  have hl : TernaryThetaAffineSourceLattice.lower (gTinv N) = 0 := by
    have := TernaryThetaAffineSourceLattice.lower_mul (gTinv N)
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have h10 : (gTinv N).val 1 0 = 0 := Tinv_entries.2.2.1
    rw [h10] at this
    exact (mul_eq_zero.mp this).resolve_left hN
  unfold TernaryThetaAffineSourceAction.act
  obtain ⟨r0, r1, r2⟩ := r
  simp only at h
  subst h
  simp [residue, TernaryThetaRectangularCosetArithmetic.representative,
    TernaryThetaAffineSourceDual.action, hl, g00, g01, g10, g11]
  done

/-- Poisson term of a residue with `r₂ = 0` and `c = 0`: the `x`-dependence is the single phase `e(m A x)`. -/
lemma kpt_row0 {N : ℕ} [NeZero N] (r : Residues (width N) (period N)) (h : r.2.2 = 0) (z τ : ℍ) (a m : ℤ) :
    kernelPoissonTerm N r z τ a 0 m =
      e ((m : ℝ) / 2 * ((r.2.1.val : ℝ) / (2 * N))) *
        Complex.exp (2 * Real.pi * Complex.I * (((r.1.val : ℝ) / (4 * N) + 2 * N * a) ^ 2 : ℝ) * (τ : ℂ)) *
        e ((m : ℝ) * ((r.1.val : ℝ) / (4 * N) + 2 * N * a) * z.re) *
        Complex.exp (-Real.pi * (z.im ^ 2 / τ.im : ℝ) * ((m : ℂ) / 2) ^ 2) := by
  unfold kernelPoissonTerm e
  rw [h]
  simp only [ZMod.val_zero, Nat.cast_zero, Int.cast_zero, zero_div, zero_add, mul_zero, zero_mul, zero_sub]
  congr 3
  · push_cast; ring_nf
  · push_cast; ring_nf
  · ring

lemma classTerm_row0_shift {N : ℕ} [NeZero N] (r : Residues (width N) (period N)) (h : r.2.2 = 0) {y : ℝ}
    (hy : 0 < y) (x : ℝ) (τ : ℍ) (n : ℕ) (a : ℤ) :
    classTerm N (r.1, r.2.1 + ((r.1.val : ℕ) : ZMod (period N)), 0) (zx y x) τ ![0, (n : ℤ)] a =
      classTerm N r (zx y (x + 1)) τ ![0, (n : ℤ)] a := by
  rw [classTerm_zero_row_of_eq _ _ _ _ _ rfl, classTerm_zero_row_of_eq _ _ _ _ _ h,
    kpt_row0 _ rfl, kpt_row0 _ h]
  simp only [zx_re hy, zx_im hy]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h0 : ((((r.2.1 + ((r.1.val : ℕ) : ZMod (period N))).val : ℤ) - r.2.1.val - r.1.val : ℤ) :
      ZMod (period N)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  obtain ⟨k, hk⟩ := h0
  have hk' : (((r.2.1 + ((r.1.val : ℕ) : ZMod (period N))).val : ℝ)) - r.2.1.val - r.1.val = 4 * N * k := by
    have := congrArg (fun t : ℤ => (t : ℝ)) hk
    simpa [period] using this
  have key : e ((-(n : ℤ) : ℤ) / 2 * (((r.2.1 + ((r.1.val : ℕ) : ZMod (period N))).val : ℝ) / (2 * N))) *
      e (((-(n : ℤ) : ℤ) : ℝ) * ((r.1.val : ℝ) / (4 * N) + 2 * N * a) * x) =
      e (((-(n : ℤ) : ℤ) : ℝ) / 2 * ((r.2.1.val : ℝ) / (2 * N))) *
      e (((-(n : ℤ) : ℤ) : ℝ) * ((r.1.val : ℝ) / (4 * N) + 2 * N * a) * (x + 1)) := by
    rw [← TernaryThetaCosetTranslation.e_add, ← TernaryThetaCosetTranslation.e_add]
    refine TernaryThetaCosetTranslation.e_eq_of_integral_sub ⟨-((n : ℤ) * k) + 2 * N * (n : ℤ) * a, ?_⟩
    push_cast
    field_simp
    linear_combination (-4 * (n : ℝ)) * hk'
  linear_combination
    (Complex.exp (2 * Real.pi * Complex.I * (((r.1.val : ℝ) / (4 * N) + 2 * N * a) ^ 2 : ℝ) * (τ : ℂ)) *
      Complex.exp (-Real.pi * (y ^ 2 / τ.im : ℝ) * (((-(n : ℤ) : ℤ) : ℂ) / 2) ^ 2)) * key

open CuspFourierPhase in
/-- Periodic averaging: the first Fourier coefficient of a continuous `1`-periodic `f` is the average over `M` periods. -/
lemma coeff_one_eq_avg (f : ℝ → ℂ) (hf : Continuous f) (hper : ∀ x, f (x + 1) = f x) (M : ℕ) (hM : 0 < M) :
    UnitIntervalFourier.coeff f 1 = (1 / (M : ℂ)) * ∫ x in (0 : ℝ)..(M : ℝ), phase (-1) x * f x := by
  set g : ℝ → ℂ := fun x => phase (-1) x * f x with hg
  have hgc : Continuous g := by
    have : Continuous (phase (-1)) := by unfold phase frequency; fun_prop
    exact this.mul hf
  have hgp : Function.Periodic g 1 := by
    intro x
    simp only [hg]
    rw [CuspFourierPhase.periodic (-1) x, hper]
  have hint : ∀ t₁ t₂, IntervalIntegrable g MeasureTheory.volume t₁ t₂ := fun _ _ => hgc.intervalIntegrable _ _
  have h1 := hgp.intervalIntegral_add_zsmul_eq (M : ℤ) 0 hint
  simp only [zero_add, zsmul_eq_mul, smul_eq_mul, mul_one, Int.cast_natCast] at h1
  have h2 : UnitIntervalFourier.coeff f 1 = ∫ x in (0 : ℝ)..1, g x := by
    unfold UnitIntervalFourier.coeff
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ico_eq_integral_Ioc]
  rw [h2]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [h1]
  field_simp

open CuspFourierPhase in
lemma integral_phase_e (c : ℂ) (t : ℝ) (M : ℕ) (hM : ∃ k : ℤ, t * M = k) :
    ∫ x in (0 : ℝ)..(M : ℝ), phase (-1) x * (c * e (t * x)) = if t = 1 then (M : ℂ) * c else 0 := by
  have hcongr : ∀ x : ℝ, phase (-1) x * (c * e (t * x)) =
      c * Complex.exp ((2 * Real.pi * Complex.I * ((t : ℂ) - 1)) * (x : ℂ)) := by
    intro x
    unfold phase frequency e
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) - 1) * (x : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (x : ℂ) + ((2 * Real.pi * (t * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_add]
    ring
  simp_rw [hcongr]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with ht
  · subst ht; simp; ring
  · obtain ⟨k, hk⟩ := hM
    have hc : (2 * Real.pi * Complex.I * ((t : ℂ) - 1)) ≠ 0 := by
      have : (t : ℂ) - 1 ≠ 0 := by
        intro h; apply ht; have := congrArg Complex.re h; simpa [sub_eq_zero] using this
      simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((2 * Real.pi * Complex.I * ((t : ℂ) - 1)) * ((M : ℝ) : ℂ)) = 1 := by
      have h2 : (2 * Real.pi * Complex.I * ((t : ℂ) - 1)) * ((M : ℝ) : ℂ) = ((k - M : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have : (t : ℂ) * (M : ℂ) = (k : ℂ) := by exact_mod_cast hk
        push_cast
        linear_combination (2 * Real.pi * Complex.I) * this
      rw [h2, Complex.exp_int_mul_two_pi_mul_I]
    rw [this]; simp

lemma classTerm_row0_phase {N : ℕ} [NeZero N] (r : Residues (width N) (period N)) (h : r.2.2 = 0) {y : ℝ}
    (hy : 0 < y) (x : ℝ) (τ : ℍ) (n : ℕ) (a : ℤ) :
    classTerm N r (zx y x) τ ![0, (n : ℤ)] a = classTerm N r (zx y 0) τ ![0, (n : ℤ)] a *
      e (-(n : ℝ) * ((r.1.val : ℝ) / (4 * N) + 2 * N * a) * x) := by
  rw [classTerm_zero_row_of_eq _ _ _ _ _ h, classTerm_zero_row_of_eq _ _ _ _ _ h, kpt_row0 _ h, kpt_row0 _ h]
  simp only [zx_re hy, zx_im hy, mul_zero]
  have e0 : e 0 = 1 := by simp [e]
  rw [e0]
  push_cast
  ring

/-- (iii-a, general `X`) uniform summable majorant for the Poisson terms on `|x| ≤ X`. -/
theorem exists_classTerm_bound_X (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y) (τ : ℍ)
    (X : ℝ) :
    ∃ M : (Fin 2 → ℤ) × ℤ → ℝ, Summable M ∧ ∀ v a (x : ℝ), |x| ≤ X →
      ‖classTerm N s (zx y x) τ v a‖ ≤ M (v, a) := by
  have hN : (4 * (N : ℤ)) ≠ 0 := by have := NeZero.ne N; omega
  obtain ⟨M0, hM0, hb⟩ := exists_dual_majorant N s X τ.re τ.im y τ.im_pos hy
  let M : (Fin 2 → ℤ) × ℤ → ℝ := fun q =>
    if (4 * (N : ℤ)) ∣ q.1 0 - (s.2.2.val : ℤ) then
      M0 (q.2, (q.1 0 - (s.2.2.val : ℤ)) / (4 * N), -(q.1 1)) else 0
  have hcomp : M ∘ clsIdx N s = M0 := by
    funext ⟨a, c, m⟩
    have h0 : (clsIdx N s (a, c, m)).1 0 = (s.2.2.val : ℤ) + 4 * N * c := rfl
    have h1 : (clsIdx N s (a, c, m)).1 1 = -m := rfl
    simp only [Function.comp, M]
    rw [if_pos (by rw [h0]; exact ⟨c, by ring⟩), h0, h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hN, neg_neg]
    rfl
  refine ⟨M, ?_, ?_⟩
  · rw [← (clsIdx_injective N s).summable_iff (f := M)]
    · rw [hcomp]; exact hM0
    · intro q hq
      simp only [M]
      rw [if_neg]
      exact fun hd => hq (mem_range_clsIdx N s q hd)
  · intro v a x hx
    by_cases hd : (4 * (N : ℤ)) ∣ v 0 - (s.2.2.val : ℤ)
    · rw [classTerm_eq_of_dvd _ _ _ _ _ _ hd, norm_kernelPoissonTerm, zx_im hy, zx_re hy]
      have := hb x hx a ((v 0 - (s.2.2.val : ℤ)) / (4 * N)) (-(v 1))
      exact this.trans (le_of_eq (if_pos hd).symm)
    · unfold classTerm
      rw [if_neg hd, norm_zero]
      exact le_of_eq (if_neg hd).symm

theorem continuous_classKernel_zx (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (y : ℝ) (hy : 0 < y) (τ : ℍ)
    (v : Fin 2 → ℤ) : Continuous (fun x : ℝ => classKernel N s (zx y x) τ v) := by
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨M, hM, hb⟩ := exists_classTerm_bound_X N s y hy τ (|x0| + 1)
  have hMa : ∀ v, Summable (fun a => M (v, a)) := fun v => hM.prod_factor v
  have hco : ContinuousOn (fun x : ℝ => classKernel N s (zx y x) τ v) (Icc (-(|x0| + 1)) (|x0| + 1)) := by
    unfold classKernel
    simp_rw [zx_im hy]
    refine continuousOn_const.mul ?_
    exact continuousOn_tsum (u := fun a => M (v, a)) (fun a => (continuous_classTerm N s y hy τ v a).continuousOn)
      (hMa v) (fun a x hx => hb v a x (abs_le.mpr hx))
  refine hco.continuousAt (Icc_mem_nhds ?_ ?_)
  · linarith [neg_abs_le x0]
  · linarith [le_abs_self x0]

lemma interval_tsum_swap (F : ℤ → ℝ → ℂ) (hc : ∀ a, Continuous (F a)) (B : ℤ → ℝ) (hB : Summable B) (M : ℝ)
    (hM : 0 ≤ M) (hb : ∀ a x, x ∈ Ioc 0 M → ‖F a x‖ ≤ B a) :
    ∫ x in (0 : ℝ)..M, ∑' a, F a x = ∑' a, ∫ x in (0 : ℝ)..M, F a x := by
  simp_rw [intervalIntegral.integral_of_le hM]
  refine (integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioc 0 M)) (fun a => (hc a).integrableOn_Ioc) ?_).symm
  refine Summable.of_norm_bounded (hB.mul_right M) fun a => ?_
  have h1 : 0 ≤ ∫ x in Ioc 0 M, ‖F a x‖ := integral_nonneg fun _ => norm_nonneg _
  rw [Real.norm_of_nonneg h1]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 M) (f := fun x => ‖F a x‖) (C := B a)
    (by simp) (fun x hx => by simpa using hb a x hx)
  rw [Real.norm_of_nonneg h1] at this
  simpa [Real.volume_real_Ioc_of_le hM] using this

open CuspFourierPhase in
lemma integral_phase_classKernel (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) {y : ℝ} (hy : 0 < y)
    (τ : ℍ) (n : ℕ) :
    ∫ x in (0 : ℝ)..((4 * N : ℕ) : ℝ), phase (-1) x * classKernel N r (zx y x) τ ![0, (n : ℤ)] =
      ((4 * N : ℕ) : ℂ) * (((y / 2 : ℝ) : ℂ) * ∑' a : ℤ,
        if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * (N : ℝ)) + 2 * (N : ℝ) * a) = 1 then
          classTerm N r (zx y 0) τ ![0, (n : ℤ)] a else 0) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  by_cases h : r.2.2 = 0
  swap
  · have h1 : ∀ x : ℝ, classKernel N r (zx y x) τ ![0, (n : ℤ)] = 0 := by
      intro x
      simp [classKernel, classTerm_zero_row_of_ne r _ τ n _ h]
    have h2 : ∀ a : ℤ, (if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * (N : ℝ)) + 2 * (N : ℝ) * a) = 1 then
          classTerm N r (zx y 0) τ ![0, (n : ℤ)] a else 0) = 0 := by
      intro a; simp [classTerm_zero_row_of_ne r _ τ n _ h]
    simp only [h1, h2, mul_zero, intervalIntegral.integral_zero, tsum_zero]
  obtain ⟨B, hB, hbd⟩ := exists_classTerm_bound_X N r y hy τ ((4 * N : ℕ) : ℝ)
  set v : Fin 2 → ℤ := ![0, (n : ℤ)] with hv
  have hint : ∀ x : ℝ, phase (-1) x * classKernel N r (zx y x) τ v =
      ((y / 2 : ℝ) : ℂ) * ∑' a : ℤ, phase (-1) x * classTerm N r (zx y x) τ v a := by
    intro x
    unfold classKernel
    rw [zx_im hy, tsum_mul_left]
    ring
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul, mul_left_comm (((4 * N : ℕ)) : ℂ)]
  congr 1
  rw [interval_tsum_swap (fun a x => phase (-1) x * classTerm N r (zx y x) τ v a)
    (fun a => by
      have : Continuous (phase (-1)) := by unfold phase frequency; fun_prop
      exact this.mul (continuous_classTerm N r y hy τ v a))
    (fun a => B (v, a)) (hB.prod_factor v) _ (by positivity) (fun a x hx => by
      rw [norm_mul, CuspFourierPhase.norm_phase, one_mul]
      exact hbd v a x (by rw [abs_of_pos hx.1]; exact hx.2))]
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  have hcong : ∀ x : ℝ, phase (-1) x * classTerm N r (zx y x) τ v a =
      phase (-1) x * (classTerm N r (zx y 0) τ v a *
        e (-(n : ℝ) * ((r.1.val : ℝ) / (4 * N) + 2 * N * a) * x)) := by
    intro x; rw [classTerm_row0_phase r h hy x τ n a]
  simp_rw [hcong]
  rw [integral_phase_e _ _ (4 * N) ⟨-((n : ℤ) * (r.1.val : ℤ) + 8 * (N : ℤ) ^ 2 * n * a), by
    push_cast; field_simp; ring⟩]
  split_ifs <;> simp

lemma act_gTinv_row2 {N : ℕ} [NeZero N] (r : Residues (width N) (period N)) :
    (TernaryThetaAffineSourceAction.act (gTinv N) r).2.2 = r.2.2 := by
  have g00 : (gTinv N).val 0 0 = 1 := Tinv_entries.1
  have g01 : (gTinv N).val 0 1 = -1 := Tinv_entries.2.1
  have g10 : (gTinv N).val 1 0 = 0 := Tinv_entries.2.2.1
  have g11 : (gTinv N).val 1 1 = 1 := Tinv_entries.2.2.2
  have hl : TernaryThetaAffineSourceLattice.lower (gTinv N) = 0 := by
    have := TernaryThetaAffineSourceLattice.lower_mul (gTinv N)
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    rw [g10] at this
    exact (mul_eq_zero.mp this).resolve_left hN
  unfold TernaryThetaAffineSourceAction.act
  obtain ⟨r0, r1, r2⟩ := r
  simp [residue, TernaryThetaRectangularCosetArithmetic.representative,
    TernaryThetaAffineSourceDual.action, hl, g00, g01, g10, g11]

lemma classKernel_row_shift {N : ℕ} [NeZero N] (r : Residues (width N) (period N)) {y : ℝ} (hy : 0 < y)
    (x : ℝ) (τ : ℍ) (n : ℕ) :
    classKernel N r (zx y (x + 1)) τ ![0, (n : ℤ)] =
      classKernel N (TernaryThetaAffineSourceAction.perm (gTinv N) r) (zx y x) τ ![0, (n : ℤ)] := by
  rw [TernaryThetaAffineSourceAction.perm_apply]
  by_cases h : r.2.2 = 0
  · rw [act_gTinv_row0 r h]
    unfold classKernel
    simp_rw [← classTerm_row0_shift r h hy x τ n]
    simp only [zx_im hy]
  · have h' : (TernaryThetaAffineSourceAction.act (gTinv N) r).2.2 ≠ 0 := by rw [act_gTinv_row2]; exact h
    simp [classKernel, classTerm_zero_row_of_ne _ _ _ _ _ h, classTerm_zero_row_of_ne _ _ _ _ _ h']

open CuspFourierPhase in
/-- Core of the frequency selection, for an arbitrary `imageU`-invariant vector. -/
lemma sel_core (N : ℕ) [NeZero N] (U : Residues (width N) (period N) → ℂ)
    (hU : U ∈ FinitePermutationProjector.fixed (imageU N)) {y : ℝ} (hy : 0 < y) (τ : ℍ) (n : ℕ) :
    ∑ r, star (U r) * UnitIntervalFourier.coeff (fun x => classKernel N r (zx y x) τ ![0, (n : ℤ)]) 1 =
      ∑ r, star (U r) * (((y / 2 : ℝ) : ℂ) * ∑' a : ℤ,
        if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * (N : ℝ)) + 2 * (N : ℝ) * a) = 1 then
          classTerm N r (zx y 0) τ ![0, (n : ℤ)] a else 0) := by
  set K : Residues (width N) (period N) → ℝ → ℂ := fun r x => classKernel N r (zx y x) τ ![0, (n : ℤ)] with hK
  have hKc : ∀ r, Continuous (K r) := fun r => continuous_classKernel_zx N r y hy τ _
  set f : ℝ → ℂ := fun x => ∑ r, star (U r) * K r x with hf
  have hfc : Continuous f := continuous_finset_sum _ fun r _ => continuous_const.mul (hKc r)
  have hper : ∀ x, f (x + 1) = f x := by
    intro x
    have hσ : ∀ r, U (TernaryThetaAffineSourceAction.perm (gTinv N) r) = U r := by
      intro r
      exact hU ⟨TernaryThetaAffineSourceAction.perm (gTinv N),
        Subgroup.subset_closure (Or.inl ⟨gTinv N, rfl⟩)⟩ r
    simp only [hf]
    rw [← Equiv.sum_comp (TernaryThetaAffineSourceAction.perm (gTinv N))
      (fun r => star (U r) * K r x)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hσ]
    exact congrArg _ (classKernel_row_shift r hy x τ n)
  have hM : 0 < 4 * N := by have := NeZero.pos N; omega
  have h1 := coeff_one_eq_avg f hfc hper (4 * N) hM
  have h2 : UnitIntervalFourier.coeff f 1 = ∑ r, star (U r) * UnitIntervalFourier.coeff (K r) 1 := by
    simp only [hf]
    rw [coeff_finset_sum Finset.univ (fun r x => star (U r) * K r x) (fun r => continuous_const.mul (hKc r))]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold UnitIntervalFourier.coeff
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x; ring
  rw [← h2]
  have h3 : ∫ x in (0 : ℝ)..((4 * N : ℕ) : ℝ), phase (-1) x * f x =
      ∑ r, star (U r) * ∫ x in (0 : ℝ)..((4 * N : ℕ) : ℝ), phase (-1) x * K r x := by
    have hph : Continuous (phase (-1)) := by unfold phase frequency; fun_prop
    simp only [hf, Finset.mul_sum]
    rw [intervalIntegral.integral_finset_sum (f := fun r x => phase (-1) x * (star (U r) * K r x))
      (fun r _ => (hph.mul (continuous_const.mul (hKc r))).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  rw [h1, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (∫ x in (0 : ℝ)..((4 * N : ℕ) : ℝ), phase (-1) x * K r x) = _ from
    integral_phase_classKernel N r hy τ n]
  have hM' : ((4 * N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

/-- **Frequency selection (leaf).**  The class `(0,n)` of `pairingCoeff`: since `Σ_r conj(G_r) classKernel_r(x)` is
`1`-periodic in `x` (translation `z ↦ z+1` permutes the residues, `G` is `imageU`-invariant), its first Fourier coefficient only sees
the terms of integral `x`-frequency `1`, i.e. those with `(−n)·A = 1`, `A = r₀/4N + 2Na`, evaluated at `x = 0`. -/
theorem Pcl_zero_class_select (F : ℍ → ℂ) (y : ℝ) (hy : 0 < y) (n : ℕ) (τ : ℍ) :
    Pcl (q * q) (shintaniVecU false F) y ![0, (n : ℤ)] τ =
      (AffineCompactAdjoint.evenWeight τ : ℂ) * ∑ r, star (shintaniVecU (q := q) false F r τ) *
        (((y / 2 : ℝ) : ℂ) * ∑' a : ℤ,
          if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)) + 2 * ((q * q : ℕ) : ℝ) * a) = 1 then
            classTerm (q * q) r (zx y 0) τ ![0, (n : ℤ)] a else 0) := by
  unfold Pcl
  congr 1
  exact sel_core (q * q) (fun r => shintaniVecU (q := q) false F r τ) (projectU_mem (q * q) _) hy τ n

/-- **L5 (zero modes).**  The `(0,0)` class has no `x`-frequency `1`; the class `(0,n)` consists of the `C = 0` terms with
`m A = 1` (`zero_mode_freq_one`, `zero_mode_int`; the partner family `−s(n,j)` is the one in class `(0,+n)`, `G(−s)=G(s)`),
so it is half of `Σ_j zeroModeTerm n j` (which carries `y` = `2 · y/2`), and is `0` if `n ∤ 4N`. -/
theorem Pcl_zero_mode (F : ℍ → ℂ) (y : ℝ) (hy : 0 < y) :
    (∀ τ : ℍ, Pcl (q * q) (shintaniVecU false F) y 0 τ = 0) ∧
    ∀ (n : ℕ) (τ : ℍ), 0 < n →
      Pcl (q * q) (shintaniVecU false F) y ![0, (n : ℤ)] τ =
        if n ∣ 4 * (q * q) then
          (1 / 2 : ℂ) * ∑ j : ZMod (period (q * q)),
            zeroModeTerm (q * q) (shintaniVecU false F) y n j τ.re τ.im
        else 0 := by
  have hN' : 0 < q * q := Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨fun τ => ?_, fun n τ hn0 => ?_⟩
  · have h0 : (0 : Fin 2 → ℤ) = ![0, ((0 : ℕ) : ℤ)] := by ext i; fin_cases i <;> simp
    rw [h0, Pcl_zero_class_select F y hy 0 τ]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    refine (tsum_congr fun a => ?_).trans tsum_zero
    rw [if_neg]; simp
  · rw [Pcl_zero_class_select F y hy n τ]
    split_ifs with hn
    · set G := shintaniVecU (q := q) false F with hG
      have hι : Function.Injective (fun j : ZMod (period (q * q)) =>
          ((-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), j, 0) :
            Residues (width (q * q)) (period (q * q)))) := by
        intro j j' h
        simpa using congrArg (fun r => r.2.1) h
      have hsum : ∑ r : Residues (width (q * q)) (period (q * q)), star (G r τ) *
          (((y / 2 : ℝ) : ℂ) * ∑' a : ℤ,
            if (-(n : ℝ)) * ((r.1.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)) + 2 * ((q * q : ℕ) : ℝ) * a) = 1 then
              classTerm (q * q) r (zx y 0) τ ![0, (n : ℤ)] a else 0) =
          ∑ j : ZMod (period (q * q)), star (G (-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), j, 0) τ) *
            (((y / 2 : ℝ) : ℂ) * kernelPoissonTerm (q * q)
              (-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), j, 0) (zx y 0) τ (-1) 0 (-(n : ℤ))) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun j : ZMod (period (q * q)) =>
            ((-((4 * (q * q) / n : ℕ) : ZMod (2 * (width (q * q)) ^ 2)), j, 0) :
              Residues (width (q * q)) (period (q * q)))))) ?_,
          Finset.sum_image (fun a _ b _ h => hι h)]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_zero_row_val hn hn0]
        · intro r _ hr
          rw [sum_zero_row_zero hn0 r (zx y 0) τ, mul_zero, mul_zero]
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
      simp only [Equiv.neg_apply]
      rw [kpt_zero_mode hn hn0 x hy τ]
      unfold zeroModeTerm
      rw [hfam, hτ, UpperHalfPlane.ofComplex_apply, hG, shintaniVecU_neg_residue F, ← e_neg_val_neg n (-x), neg_neg]
      simp only [AffineCompactAdjoint.evenWeight]
      push_cast
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [sum_zero_row_zero hn0 r (zx y 0) τ (fun h => hn h.1)]
      simp

theorem vecAct_mk_eq (a b : ℤ) (γ : SL(2, ℤ)) :
    (![a, b] ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) = ![(vecAct (a, b) γ).1, (vecAct (a, b) γ).2] := by
  ext i; fin_cases i <;> simp [vecAct, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- **L6 (lattice unfolding)**, derived from `lattice_unfold` of `LatticeUnfold.lean` by adapting
`ℤ × ℤ` / `ℕ+` to `Fin 2 → ℤ` / `ℕ`.  `f v (γ τ) = f (v γ) τ` for `γ ∈ SL₂(ℤ)`, `f (−v) = f v`, `Σ_v |f v τ| < ∞`:
`Σ_{v ∈ ℤ²} f v τ = f 0 τ + 2 Σ_{n ≥ 1} Σ_{Γ∞\PSL₂(ℤ)} f ((0,n)γ) τ`, the family over cosets being summable for each `n`. -/
theorem lattice_unfold_vec (f : (Fin 2 → ℤ) → ℍ → ℂ)
    (hcov : ∀ (γ : SL(2, ℤ)) (v : Fin 2 → ℤ) (τ : ℍ),
      f v (γ • τ) = f (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (heven : ∀ v τ, f (-v) τ = f v τ) (hsum : ∀ τ, Summable fun v => ‖f v τ‖) (τ : ℍ) :
    (∀ n : ℕ, Summable fun c : HyperbolicQuotient.EffectiveModular ⧸ infStab =>
        f ![0, (n : ℤ) + 1] ((Quotient.out c)⁻¹ • τ)) ∧
    ∑' v, f v τ = f 0 τ + 2 * ∑' n : ℕ, orbitSumInf (f ![0, (n : ℤ) + 1]) τ := by
  set f' : ℤ × ℤ → ℍ → ℂ := fun p τ => f ![p.1, p.2] τ with hf'
  have hcov' : ∀ (γ : SL(2, ℤ)) v τ, f' v (γ • τ) = f' (vecAct v γ) τ := by
    intro γ v τ
    simp only [hf']
    rw [hcov, vecAct_mk_eq]
  have heven' : ∀ v τ, f' (-v) τ = f' v τ := by
    intro v τ
    simp only [hf']
    rw [← heven ![v.1, v.2] τ]
    congr 1
    ext i; fin_cases i <;> simp
  have hinj : Function.Injective (fun p : ℤ × ℤ => (![p.1, p.2] : Fin 2 → ℤ)) := by
    intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact Prod.ext h0 h1
  have hsum' : Summable fun v : ℤ × ℤ => f' v τ :=
    ((hsum τ).of_norm).comp_injective hinj
  have hfull : ∀ v : Fin 2 → ℤ, v = ![v 0, v 1] := by
    intro v; ext i; fin_cases i <;> rfl
  have hU := lattice_unfold f' hcov' heven' τ hsum'
  -- coset summability
  set G : ℕ+ × ((EffectiveModular ⧸ infStab) × Bool) → ℂ := fun x => f' (latticeEquiv x).1 τ with hG
  have hGs : Summable G :=
    (latticeEquiv.summable_iff (f := fun v : {v : ℤ × ℤ // v ≠ 0} => f' v τ)).mpr (hsum'.subtype _)
  refine ⟨fun n => ?_, ?_⟩
  · have hs := hGs.prod_factor ⟨n + 1, Nat.succ_pos n⟩
    have h2 : Summable fun c : EffectiveModular ⧸ infStab =>
        G (⟨n + 1, Nat.succ_pos n⟩, (c, false)) :=
      hs.comp_injective (fun c c' h => by simpa using h)
    refine h2.congr fun c => ?_
    simp only [hG, latticeEquiv, Equiv.ofBijective_apply, sgn_false]
    show f' (((n : ℤ) + 1) • cosetRow c) τ = f' (0, (n : ℤ) + 1) _
    rw [liftInv_smul, hcov', vecAct_zero]
    rfl
  · have e1 : ∑' v : Fin 2 → ℤ, f v τ = ∑' p : ℤ × ℤ, f' p τ := by
      rw [← (finTwoArrowEquiv ℤ).tsum_eq (fun p => f' p τ)]
      refine tsum_congr fun v => ?_
      show f v τ = f ![v 0, v 1] τ
      exact congrArg (fun w => f w τ) (hfull v)
    have e2 : ∑' p : ℤ × ℤ, f' p τ = f' 0 τ + ∑' v : {v : ℤ × ℤ // v ≠ 0}, f' v τ := by
      rw [hsum'.tsum_eq_add_tsum_ite 0]
      congr 1
      refine Eq.trans (tsum_congr fun v => ?_)
        (tsum_subtype {v : ℤ × ℤ | v ≠ 0} (fun v => f' v τ)).symm
      by_cases hv : v = 0 <;> simp [Set.indicator, hv]
    have e3 : f 0 τ = f' 0 τ := by
      simp only [hf']
      congr 1; ext i; fin_cases i <;> rfl
    have e4 : ∑' n : ℕ+, orbitSumInf (f' (0, (n : ℤ))) τ =
        ∑' n : ℕ, orbitSumInf (f ![0, (n : ℤ) + 1]) τ := by
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => orbitSumInf (f' (0, (n : ℤ))) τ)]
      refine tsum_congr fun n => ?_
      simp only [hf']
      push_cast
      rfl
    rw [e1, e2, e3, hU, e4]

/-! ### L4: all of `SL₂(ℤ)` from the generators -/

/-- **L4.**  A class-covariance law for `S` and `T` (right action on row vectors, trivial multiplier) holds for all of
`SL₂(ℤ)`.  (Specialisation of the abstract `GeneratorCovariance.law_SL2Z`.) -/
theorem law_SL2Z_pair {P : (Fin 2 → ℤ) → ℍ → ℂ}
    (hS : ∀ v τ, P v (ModularGroup.S • τ) = P (v ᵥ* (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hT : ∀ v τ, P v (ModularGroup.T • τ) = P (v ᵥ* (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (γ : SL(2, ℤ)) :
    ∀ (v : Fin 2 → ℤ) (τ : ℍ), P v (γ • τ) = P (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hS
    · exact hT
  | one => intro v τ; simp
  | mul x y _ _ hx hy =>
    intro v τ
    rw [mul_smul, hx, hy, Matrix.vecMul_vecMul, Matrix.SpecialLinearGroup.coe_mul]
  | inv x _ hx =>
    intro v τ
    have := hx (v ᵥ* ((x⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) (x⁻¹ • τ)
    rw [smul_inv_smul, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one] at this
    exact this.symm

/-! ### `pairingCoeff_orbit` from the leaves -/

/-- **S3a-ii′ (pairingCoeff_orbit).**  The orbit-decomposition identity: `pairingCoeff = orbitSumInf zeroModeP`
(constant `1`; see the module docstring).  Proved from L1, L2, L3, L5, L6, L7 and L4. -/
theorem pairingCoeff_orbit {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (y : ℝ) (hy : 0 < y) (τ : ℍ) :
    pairingCoeff (q * q) (shintaniVecU false F) y τ =
      orbitSumInf (fun τ' : ℍ => zeroModeP (q * q) (shintaniVecU false F) y τ'.re τ'.im) τ := by
  set G := shintaniVecU (q := q) false F with hG
  set f : (Fin 2 → ℤ) → ℍ → ℂ := fun v τ => Pcl (q * q) G y v τ with hf
  have hcov : ∀ (γ : SL(2, ℤ)) (v : Fin 2 → ℤ) (τ : ℍ),
      f v (γ • τ) = f (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) τ :=
    fun γ => law_SL2Z_pair (P := f) (fun v τ => Pcl_S hF y hy v τ) (fun v τ => Pcl_T (q := q) F y hy v τ) γ
  have hsum : ∀ τ, Summable fun v => ‖f v τ‖ :=
    fun τ => (pairingCoeff_eq_tsum (q := q) F y hy τ).1.norm
  obtain ⟨hsumc, hunf⟩ := lattice_unfold_vec f hcov (fun v τ => Pcl_neg (q := q) F y hy v τ) hsum τ
  rw [(pairingCoeff_eq_tsum (q := q) F y hy τ).2]
  obtain ⟨h0, hn⟩ := Pcl_zero_mode (q := q) F y hy
  -- the individual `n`-families
  set Z : ℕ → ℍ → ℂ := fun n τ' => ∑ j : ZMod (period (q * q)),
    zeroModeTerm (q * q) G y n j τ'.re τ'.im with hZ
  set g : ℕ → ℍ → ℂ := fun n τ' => if n ∣ 4 * (q * q) then (1 / 2 : ℂ) * Z n τ' else 0 with hg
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
    have h2 := this.mul_left 2
    refine h2.congr fun c => ?_
    ring
  have horb : ∀ n : ℕ, orbitSumInf (g n) τ =
      if n ∣ 4 * (q * q) then (1 / 2 : ℂ) * orbitSumInf (Z n) τ else 0 := by
    intro n
    unfold orbitSumInf
    by_cases h : n ∣ 4 * (q * q)
    · simp only [hg, if_pos h]; exact tsum_mul_left
    · simp [hg, h]
  -- assemble
  have hzP : orbitSumInf (fun τ' : ℍ => zeroModeP (q * q) G y τ'.re τ'.im) τ =
      ∑ n ∈ (4 * (q * q)).divisors, orbitSumInf (Z n) τ := by
    unfold orbitSumInf
    have : ∀ c : HyperbolicQuotient.EffectiveModular ⧸ infStab,
        zeroModeP (q * q) G y ((Quotient.out c)⁻¹ • τ).re ((Quotient.out c)⁻¹ • τ).im =
          ∑ n ∈ (4 * (q * q)).divisors, Z n ((Quotient.out c)⁻¹ • τ) := fun c => rfl
    simp_rw [this]
    exact Summable.tsum_finsetSum hsumZ
  rw [hunf, hzP, show f 0 τ = 0 from h0 τ, zero_add]
  simp_rw [hfg]
  have hshift : ∑' n : ℕ, orbitSumInf (g (n + 1)) τ = ∑ n ∈ (4 * (q * q)).divisors, (1 / 2 : ℂ) * orbitSumInf (Z n) τ := by
    set h : ℕ → ℂ := fun n => orbitSumInf (g n) τ with hh
    have hsupp : ∀ n ∉ (4 * (q * q)).divisors, h n = 0 := by
      intro n hnd
      have : ¬ n ∣ 4 * (q * q) := fun hd => hnd (Nat.mem_divisors.mpr ⟨hd, by have := NeZero.pos q; positivity⟩)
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
  ring

end DirichletWeylBound.POS.Unit.Xi
