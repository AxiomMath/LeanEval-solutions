module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MixedModelDefs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MixedModelSFactor
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MixedModelSPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MixedModelSExp
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorIsometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicFourierTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitIntervalFourier

set_option maxSynthPendingDepth 3

/-!
# Mixed model: the `S`-law of a Poisson class

`classKernel_inverted`: for the class `v` and `vS = (v 1, -v 0)`,
`K^v_r(-1/τ) = sFactor(τ) · Σ_s conj(sPhase r s) · K^{vS}_s(τ)`
(Poisson summation in the `A`-variable, `jacobiTheta₂_functional_equation`; the finite Gauss sums over `s₁`, `s₀ mod 8N²`).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open scoped Classical MatrixGroups Matrix

/-- `conj (sPhase r s) = sPhase r (-s)`. -/
lemma star_sPhase (A N : ℕ) [NeZero A] [NeZero N] (r s : Residues A N) :
    star (TernaryThetaRectangularVectorPhase.sPhase A N r s) =
      TernaryThetaRectangularVectorPhase.sPhase A N r (-s) := by
  obtain ⟨w, rfl⟩ := residue_surjective A N s
  rw [← map_neg, ← TernaryThetaRectangularVectorPhase.sPhase_residue,
    ← TernaryThetaRectangularVectorPhase.sPhase_residue]
  set x := TernaryThetaPolar.polar (TernaryThetaRectangularVectorKernel.realParameter A N
    (TernaryThetaRectangularCosetArithmetic.representative A N r))
    (TernaryThetaRectangularVectorKernel.realParameter A N w) with hx
  have : TernaryThetaPolar.polar (TernaryThetaRectangularVectorKernel.realParameter A N
    (TernaryThetaRectangularCosetArithmetic.representative A N r))
    (TernaryThetaRectangularVectorKernel.realParameter A N (-w)) = -x := by
    simp only [hx, TernaryThetaRectangularVectorKernel.realParameter_formula, TernaryThetaPolar.polar]
    simp
    ring
  rw [this]
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_neg]
  push_cast
  ring

/-- Hermitian pairing of `transform` against the conjugate-phase transform. -/
lemma sum_star_transform_mul (A N : ℕ) [NeZero A] [NeZero N] (U c : Residues A N → ℂ) :
    ∑ r, star (TernaryThetaRectangularVectorIsometry.transform A N U r) *
        (∑ t, star (TernaryThetaRectangularVectorPhase.sPhase A N r t) * c t) =
      (2 * (A : ℂ) ^ 2 * (N : ℂ) ^ 2) * ∑ s, star (U s) * c (-s) := by
  have h := TernaryThetaRectangularVectorIsometry.transform_hermitian A N (fun s => c (-s)) U
  have h2 : ∀ r, ∑ t, star (TernaryThetaRectangularVectorPhase.sPhase A N r t) * c t =
      TernaryThetaRectangularVectorIsometry.transform A N (fun s => c (-s)) r := by
    intro r
    unfold TernaryThetaRectangularVectorIsometry.transform
    refine Fintype.sum_equiv (Equiv.neg (Residues A N)) _ _ (fun t => ?_)
    simp [star_sPhase, neg_neg]
  simp_rw [h2, mul_comm (star _)]
  rw [h]

/-- Linearity of the unit-interval Fourier coefficient for a finite combination of integrable functions. -/
theorem coeff_fsum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (f : ι → ℝ → ℂ)
    (hf : ∀ i, IntegrableOn (f i) (Set.Ico (0 : ℝ) 1)) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x => ∑ i ∈ s, a i * f i x) n =
      ∑ i ∈ s, a i * UnitIntervalFourier.coeff (f i) n := by
  unfold UnitIntervalFourier.coeff
  simp_rw [Finset.mul_sum]
  rw [MeasureTheory.integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x; ring
  · intro i _
    have := (PeriodicFourierTransfer.weighted_integrable (hf i) n).const_mul (a i)
    simpa only [mul_left_comm] using this

theorem coeff_const_mul' (f : ℝ → ℂ) (c : ℂ) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x => c * f x) n = c * UnitIntervalFourier.coeff f n := by
  unfold UnitIntervalFourier.coeff
  rw [← MeasureTheory.integral_const_mul]
  congr 1; funext x; ring

/-- Normal form of a Poisson term: `phase(s₁, m) · G_z(C, m) · Ea` with `w = Cτ − m/2`. -/
theorem kernelPoissonTerm_eq (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) (a c m : ℤ) :
    kernelPoissonTerm N s z τ a c m =
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (s.2.1.val : ℂ) / (4 * N))) *
      (Complex.exp (2 * Real.pi * Complex.I * (((s.2.2.val : ℂ) / 2 + 2 * N * c) * (τ : ℂ) - (m : ℂ) / 2) *
          (((s.2.2.val : ℂ) / 2 + 2 * N * c) * (z.re ^ 2 + z.im ^ 2 : ℝ))) *
        Complex.exp (-Real.pi * (z.im ^ 2 / τ.im : ℝ) *
          (((s.2.2.val : ℂ) / 2 + 2 * N * c) * (τ : ℂ) - (m : ℂ) / 2) ^ 2)) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * ((s.1.val : ℂ) / (4 * N) + 2 * N * a) ^ 2 -
        2 * Real.pi * Complex.I * (2 * (((s.2.2.val : ℂ) / 2 + 2 * N * c) * (τ : ℂ) - (m : ℂ) / 2) * z.re) *
          ((s.1.val : ℂ) / (4 * N) + 2 * N * a)) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold kernelPoissonTerm
  simp only [← Complex.exp_add, Complex.normSq_apply]
  congr 1
  have e1 : ((z : ℂ).re) = z.re := rfl
  have e2 : ((z : ℂ).im) = z.im := rfl
  simp only [e1, e2]
  push_cast
  field_simp
  ring

/-- The cast identity `r₂ / 2 + 2N c = C` for the class of `v` (when `4N ∣ v 0 - r₂`). -/
theorem classC_cast (N : ℕ) [NeZero N] (r2 : ℕ) (u : ℤ) (hd : (4 * (N : ℤ)) ∣ u - (r2 : ℤ)) :
    ((r2 : ℂ) / 2 + 2 * N * (((u - (r2 : ℤ)) / (4 * N) : ℤ) : ℂ)) = (u : ℂ) / 2 := by
  have h := Int.mul_ediv_cancel' hd
  have h' : ((4 * (N : ℤ) : ℤ) : ℂ) * (((u - (r2 : ℤ)) / (4 * N) : ℤ) : ℂ) = ((u - (r2 : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast h
  push_cast at h'
  linear_combination (1 / 2 : ℂ) * h'

/-- A class term, in normal form, when `4N ∣ v 0 - r₂`. -/
theorem classKernel_eq_of_dvd (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z σ : ℍ) (v : Fin 2 → ℤ)
    (hd : (4 * (N : ℤ)) ∣ v 0 - (r.2.2.val : ℤ)) :
    classKernel N r z σ v = ((z.im / 2 : ℝ) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (((-v 1 : ℤ) : ℂ) * (r.2.1.val : ℂ) / (4 * N))) *
        (Complex.exp (2 * Real.pi * Complex.I * ((v 0 : ℂ) / 2 * (σ : ℂ) + (v 1 : ℂ) / 2) *
            ((v 0 : ℂ) / 2 * (z.re ^ 2 + z.im ^ 2 : ℝ))) *
          Complex.exp (-Real.pi * (z.im ^ 2 / σ.im : ℝ) * ((v 0 : ℂ) / 2 * (σ : ℂ) + (v 1 : ℂ) / 2) ^ 2))) *
      ∑' a : ℤ, Complex.exp (2 * Real.pi * Complex.I * (σ : ℂ) * ((r.1.val : ℂ) / (4 * N) + 2 * N * a) ^ 2 -
        2 * Real.pi * Complex.I * (2 * ((v 0 : ℂ) / 2 * (σ : ℂ) + (v 1 : ℂ) / 2) * z.re) *
          ((r.1.val : ℂ) / (4 * N) + 2 * N * a)) := by
  unfold classKernel
  conv_rhs => rw [mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun a => ?_
  unfold classTerm
  rw [if_pos hd, kernelPoissonTerm_eq, classC_cast N r.2.2.val (v 0) hd]
  have : ((-(v 1) : ℤ) : ℂ) / 2 = -((v 1 : ℂ) / 2) := by push_cast; ring
  push_cast
  have e3 : (v 0 : ℂ) / 2 * (σ : ℂ) - -(v 1 : ℂ) / 2 = (v 0 : ℂ) / 2 * (σ : ℂ) + (v 1 : ℂ) / 2 := by ring
  rw [e3]

/-- Orthogonality of additive characters of `ZMod M` (explicit form). -/
theorem sum_zmod_exp (M : ℕ) [NeZero M] (k : ℤ) :
    ∑ j : ZMod M, Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (j.val : ℂ) / M)) =
      if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / M)) with hζ
  have h1 : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ) / M)) = ζ ^ j := by
    intro j
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1; ring
  rw [PeriodicFourierTransfer.sum_zmod M (fun j => Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ) / M)))]
  simp_rw [h1]
  have hζM : ζ ^ M = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have : (M : ℂ) * (2 * Real.pi * Complex.I * ((k : ℂ) / M)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hd
  · obtain ⟨c, rfl⟩ := hd
    have : ζ = 1 := by
      rw [hζ]
      have : 2 * Real.pi * Complex.I * (((M * c : ℤ) : ℂ) / M) = (c : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [this]
  · have hne : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      apply hd
      refine ⟨n, ?_⟩
      have : ((k : ℂ)) = (M : ℂ) * (n : ℂ) := by
        field_simp at hn
        exact hn
      exact_mod_cast this
    rw [geom_sum_eq hne, hζM]
    simp

/-- Splitting `ℤ` into residue classes mod `M`. -/
theorem sum_tsum_reindex (M : ℕ) [NeZero M] (g : ℤ → ℂ) (hg : Summable g) :
    ∑ j : ZMod M, ∑' a : ℤ, g ((j.val : ℤ) + M * a) = ∑' n, g n := by
  have e := Int.divModEquiv M
  have h1 : ∑' n, g n = ∑' p : ℤ × Fin M, g (p.1 * M + (p.2 : ℕ)) := by
    rw [← (Int.divModEquiv M).symm.tsum_eq g]
    rfl
  have hs : Summable (fun p : ℤ × Fin M => g (p.1 * M + (p.2 : ℕ))) :=
    (Int.divModEquiv M).symm.summable_iff.mpr hg
  have hs' : Summable (fun p : Fin M × ℤ => g (p.2 * M + (p.1 : ℕ))) :=
    (Equiv.prodComm (Fin M) ℤ).summable_iff.mpr hs
  have h2 : ∑' p : ℤ × Fin M, g (p.1 * M + (p.2 : ℕ)) = ∑' p : Fin M × ℤ, g (p.2 * M + (p.1 : ℕ)) :=
    ((Equiv.prodComm (Fin M) ℤ).tsum_eq (fun p : ℤ × Fin M => g (p.1 * M + (p.2 : ℕ)))).symm
  rw [h1, h2, hs'.tsum_prod, tsum_fintype]
  have h3 := PeriodicFourierTransfer.sum_zmod M (fun j => ∑' a : ℤ, g ((j : ℤ) + M * a))
  rw [h3, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => tsum_congr fun a => ?_
  congr 1; ring

/-- Explicit conjugate phase of the Fourier matrix. -/
theorem star_sPhase_eq (N : ℕ) [NeZero N] (r s : Residues (width N) (period N)) :
    star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r s) =
      Complex.exp (2 * Real.pi * Complex.I * (-((r.1.val : ℂ) * (s.1.val : ℂ) / (8 * (N : ℂ) ^ 2) +
        ((r.2.1.val : ℂ) * (s.2.2.val : ℂ) + (r.2.2.val : ℂ) * (s.2.1.val : ℂ)) / (4 * N)))) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [TernaryThetaRectangularVectorPhase.sPhase_formula]
  unfold TernaryThetaCosetTranslation.e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [TernaryThetaRectangularCosetArithmetic.representative, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ZMod.cast_eq_val, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h1 : ((width N : ℕ) : ℝ) = 2 * N := by simp [width]
  have h2 : ((period N : ℕ) : ℝ) = 4 * N := by simp [period]
  rw [h1, h2]
  push_cast
  field_simp
  ring

theorem classKernel_eq_zero_of_not_dvd (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z σ : ℍ)
    (v : Fin 2 → ℤ) (hd : ¬ (4 * (N : ℤ)) ∣ v 0 - (r.2.2.val : ℤ)) : classKernel N r z σ v = 0 := by
  unfold classKernel classTerm
  simp only [if_neg hd, tsum_zero, mul_zero]

/-- `4N ∣ u - j.val` iff `j = u` in `ZMod (4N)`. -/
theorem dvd_sub_val_iff (N : ℕ) [NeZero N] (j : ZMod (period N)) (u : ℤ) :
    (4 * (N : ℤ)) ∣ u - (j.val : ℤ) ↔ j = (u : ZMod (period N)) := by
  have h4 : ((period N : ℕ) : ℤ) = 4 * (N : ℤ) := by simp [period]
  rw [← h4, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sub_eq_zero, eq_comm]

/-- The value of a single summand of the right-hand side, for `s₂ = v 1`. -/
theorem Phi_eq (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ)
    (s : Residues (width N) (period N)) (hs : s.2.2 = ((v 1 : ℤ) : ZMod (period N))) :
    star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r s) *
        classKernel N s z τ ![v 1, -v 0] =
      ((z.im / 2 : ℝ) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) *
            ((v 1 : ℂ) / 2 * (z.re ^ 2 + z.im ^ 2 : ℝ))) *
        Complex.exp (-Real.pi * (z.im ^ 2 / τ.im : ℝ) * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) ^ 2)) *
      Complex.exp (2 * Real.pi * Complex.I * (-(r.2.1.val : ℂ) * (s.2.2.val : ℂ) / (4 * N))) *
      Complex.exp (2 * Real.pi * Complex.I * (((v 0 - (r.2.2.val : ℤ) : ℤ) : ℂ) * (s.2.1.val : ℂ) / (4 * N))) *
      (Complex.exp (2 * Real.pi * Complex.I * (-((r.1.val : ℂ) * (s.1.val : ℂ) / (8 * (N : ℂ) ^ 2)))) *
        ∑' a : ℤ, Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * ((s.1.val : ℂ) / (4 * N) + 2 * N * a) ^ 2 -
        2 * Real.pi * Complex.I * (2 * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) * z.re) *
          ((s.1.val : ℂ) / (4 * N) + 2 * N * a))) := by
  have hd : (4 * (N : ℤ)) ∣ ![v 1, -v 0] 0 - (s.2.2.val : ℤ) := by
    simpa using (dvd_sub_val_iff N s.2.2 (v 1)).mpr hs
  rw [classKernel_eq_of_dvd N s z τ _ hd, star_sPhase_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hX : Complex.exp (2 * Real.pi * Complex.I *
        -((r.1.val : ℂ) * (s.1.val : ℂ) / (8 * (N : ℂ) ^ 2) +
          ((r.2.1.val : ℂ) * (s.2.2.val : ℂ) + (r.2.2.val : ℂ) * (s.2.1.val : ℂ)) / (4 * N))) *
      Complex.exp (2 * Real.pi * Complex.I * (((- -v 0 : ℤ) : ℂ) * (s.2.1.val : ℂ) / (4 * N))) =
      Complex.exp (2 * Real.pi * Complex.I * (-(r.2.1.val : ℂ) * (s.2.2.val : ℂ) / (4 * N))) *
      Complex.exp (2 * Real.pi * Complex.I * (((v 0 - (r.2.2.val : ℤ) : ℤ) : ℂ) * (s.2.1.val : ℂ) / (4 * N))) *
      Complex.exp (2 * Real.pi * Complex.I * (-((r.1.val : ℂ) * (s.1.val : ℂ) / (8 * (N : ℂ) ^ 2)))) := by
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (((z.im / 2 : ℝ) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) *
            ((v 1 : ℂ) / 2 * (z.re ^ 2 + z.im ^ 2 : ℝ))) *
        Complex.exp (-Real.pi * (z.im ^ 2 / τ.im : ℝ) * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) ^ 2)) *
      ∑' a : ℤ, Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * ((s.1.val : ℂ) / (4 * N) + 2 * N * a) ^ 2 -
        2 * Real.pi * Complex.I * (2 * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) * z.re) *
          ((s.1.val : ℂ) / (4 * N) + 2 * N * a))) * hX

/-- The `A`-sum of the right-hand side, reindexed over `ℤ`. -/
theorem rhs_A_sum (N : ℕ) [NeZero N] (R : ℕ) (z τ : ℍ) (w : ℂ) :
    ∑ j : ZMod (2 * (width N) ^ 2), (Complex.exp (2 * Real.pi * Complex.I * (-((R : ℂ) * (j.val : ℂ) / (8 * (N : ℂ) ^ 2)))) *
        ∑' a : ℤ, Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * ((j.val : ℂ) / (4 * N) + 2 * N * a) ^ 2 -
          2 * Real.pi * Complex.I * (2 * w * z.re) * ((j.val : ℂ) / (4 * N) + 2 * N * a))) =
      ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (-((R : ℂ) * (n : ℂ) / (8 * (N : ℂ) ^ 2)))) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * ((n : ℂ) / (4 * N)) ^ 2 -
          2 * Real.pi * Complex.I * (2 * w * z.re) * ((n : ℂ) / (4 * N))) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set g : ℤ → ℂ := fun n => Complex.exp (2 * Real.pi * Complex.I * (-((R : ℂ) * (n : ℂ) / (8 * (N : ℂ) ^ 2)))) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * ((n : ℂ) / (4 * N)) ^ 2 -
          2 * Real.pi * Complex.I * (2 * w * z.re) * ((n : ℂ) / (4 * N))) with hg
  have hsum : Summable g := by
    have h := (summable_jacobiTheta₂_term_iff (-(R : ℂ) / (8 * (N : ℂ) ^ 2) - w * z.re / (2 * N))
      ((τ : ℂ) / (8 * (N : ℂ) ^ 2))).mpr (by
        have : ((τ : ℂ) / (8 * (N : ℂ) ^ 2)).im = τ.im / (8 * (N : ℝ) ^ 2) := by
          have : (8 * (N : ℂ) ^ 2) = ((8 * (N : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.div_ofReal_im]; rfl
        rw [this]
        have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
        have := τ.im_pos
        positivity)
    refine h.congr fun n => ?_
    simp only [hg, jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  have hM : ((2 * (width N) ^ 2 : ℕ) : ℤ) = 8 * (N : ℤ) ^ 2 := by simp [width]; ring
  have := sum_tsum_reindex (2 * (width N) ^ 2) g hsum
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  simp only [hg, hM]
  rw [← Complex.exp_add, ← Complex.exp_add]
  symm
  have key : (2 * Real.pi * Complex.I * -((R : ℂ) * (((j.val : ℤ) + 8 * (N : ℤ) ^ 2 * a : ℤ) : ℂ) / (8 * (N : ℂ) ^ 2)) +
        (2 * Real.pi * Complex.I * (τ : ℂ) * ((((j.val : ℤ) + 8 * (N : ℤ) ^ 2 * a : ℤ) : ℂ) / (4 * N)) ^ 2 -
          2 * Real.pi * Complex.I * (2 * w * z.re) * ((((j.val : ℤ) + 8 * (N : ℤ) ^ 2 * a : ℤ) : ℂ) / (4 * N)))) =
      (2 * Real.pi * Complex.I * -((R : ℂ) * (j.val : ℂ) / (8 * (N : ℂ) ^ 2)) +
        (2 * Real.pi * Complex.I * (τ : ℂ) * ((j.val : ℂ) / (4 * N) + 2 * N * a) ^ 2 -
          2 * Real.pi * Complex.I * (2 * w * z.re) * ((j.val : ℂ) / (4 * N) + 2 * N * a))) +
        ((-(R * a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [key, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Reduction of the right-hand side: the finite sums over `s₂, s₁, s₀` collapse. -/
theorem rhs_reduce (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) :
    ∑ s : Residues (width N) (period N), star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r s) *
        classKernel N s z τ ![v 1, -v 0] =
      ((z.im / 2 : ℝ) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) *
            ((v 1 : ℂ) / 2 * (z.re ^ 2 + z.im ^ 2 : ℝ))) *
        Complex.exp (-Real.pi * (z.im ^ 2 / τ.im : ℝ) * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) ^ 2)) *
      Complex.exp (2 * Real.pi * Complex.I * (-(r.2.1.val : ℂ) * ((((v 1 : ℤ) : ZMod (period N))).val : ℂ) / (4 * N))) *
      (∑ j : ZMod (period N), Complex.exp (2 * Real.pi * Complex.I *
          (((v 0 - (r.2.2.val : ℤ) : ℤ) : ℂ) * (j.val : ℂ) / (4 * N)))) *
      ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (-((r.1.val : ℂ) * (n : ℂ) / (8 * (N : ℂ) ^ 2)))) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * ((n : ℂ) / (4 * N)) ^ 2 -
          2 * Real.pi * Complex.I * (2 * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) * z.re) *
            ((n : ℂ) / (4 * N))) := by
  rw [← rhs_A_sum N r.1.val z τ ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h2 : ∀ (s0 : ZMod (2 * (width N) ^ 2)) (s1 : ZMod (period N)),
      ∑ s2 : ZMod (period N), star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r (s0, s1, s2)) *
        classKernel N (s0, s1, s2) z τ ![v 1, -v 0] =
      star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r (s0, s1, ((v 1 : ℤ) : ZMod (period N)))) *
        classKernel N (s0, s1, ((v 1 : ℤ) : ZMod (period N))) z τ ![v 1, -v 0] := by
    intro s0 s1
    refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun s2 _ hne => ?_
    rw [classKernel_eq_zero_of_not_dvd, mul_zero]
    intro hd
    apply hne
    simpa using (dvd_sub_val_iff N s2 (v 1)).mp (by simpa using hd)
  simp_rw [h2]
  have h3 : ∀ (s0 : ZMod (2 * (width N) ^ 2)) (s1 : ZMod (period N)),
      star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r (s0, s1, ((v 1 : ℤ) : ZMod (period N)))) *
        classKernel N (s0, s1, ((v 1 : ℤ) : ZMod (period N))) z τ ![v 1, -v 0] = _ :=
    fun s0 s1 => Phi_eq N r z τ v (s0, s1, ((v 1 : ℤ) : ZMod (period N))) rfl
  simp_rw [h3]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem im_inverted_cast (τ : ℍ) :
    (((TernaryThetaFourierInversion.inverted τ).im : ℝ) : ℂ) =
      (τ.im : ℂ) / ((τ : ℂ) * ((τ : ℂ) - 2 * (τ.im : ℂ) * Complex.I)) := by
  rw [POS.Equiv.im_inverted]
  have hc : (starRingEnd ℂ) (τ : ℂ) = (τ : ℂ) - 2 * (τ.im : ℂ) * Complex.I := by
    have := Complex.sub_conj (τ : ℂ)
    push_cast at this
    have h2 : ((τ : ℂ).im) = τ.im := rfl
    rw [h2] at this
    linear_combination -this
  have hn : ((‖(τ : ℂ)‖ ^ 2 : ℝ) : ℂ) = (τ : ℂ) * ((τ : ℂ) - 2 * (τ.im : ℂ) * Complex.I) := by
    rw [← hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  push_cast at hn
  rw [hn]

theorem phase_eq_residues (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (v1 : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((-v1 : ℤ) : ℂ) * (r.2.1.val : ℂ) / (4 * N))) =
      Complex.exp (2 * Real.pi * Complex.I * (-(r.2.1.val : ℂ) * ((((v1 : ℤ) : ZMod (period N))).val : ℂ) / (4 * N))) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  obtain ⟨c, hc⟩ := (dvd_sub_val_iff N ((v1 : ℤ) : ZMod (period N)) v1).mpr rfl
  have hc' : (v1 : ℂ) - ((((v1 : ℤ) : ZMod (period N))).val : ℂ) = 4 * N * c := by
    exact_mod_cast hc
  have e : ((-v1 : ℤ) : ℂ) * (r.2.1.val : ℂ) / (4 * N) =
      -(r.2.1.val : ℂ) * ((((v1 : ℤ) : ZMod (period N))).val : ℂ) / (4 * N) + ((-(c * (r.2.1.val : ℤ)) : ℤ) : ℂ) := by
    push_cast
    field_simp
    linear_combination (-(r.2.1.val : ℂ)) * hc'
  have : 2 * Real.pi * Complex.I * (((-v1 : ℤ) : ℂ) * (r.2.1.val : ℂ) / (4 * N)) =
      2 * Real.pi * Complex.I * (-(r.2.1.val : ℂ) * ((((v1 : ℤ) : ZMod (period N))).val : ℂ) / (4 * N)) +
        ((-(c * (r.2.1.val : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [e]; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Termwise matching of the dual Gaussian with the right-hand side Gaussian. -/
theorem term_match (N : ℕ) [NeZero N] (R : ℤ) (z τ : ℍ) (v : Fin 2 → ℤ) (n : ℤ) :
    (Complex.exp (2 * Real.pi * Complex.I * ((v 0 : ℂ) / 2 * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ) +
          (v 1 : ℂ) / 2) * ((v 0 : ℂ) / 2 * (z.re ^ 2 + z.im ^ 2 : ℝ))) *
        Complex.exp (-Real.pi * (z.im ^ 2 / (TernaryThetaFourierInversion.inverted τ).im : ℝ) *
          ((v 0 : ℂ) / 2 * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ) + (v 1 : ℂ) / 2) ^ 2)) *
      (Complex.exp (2 * Real.pi * Complex.I * ((R : ℂ) ^ 2 * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ) / (16 * N ^ 2) -
          (2 * ((v 0 : ℂ) / 2 * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ) + (v 1 : ℂ) / 2) * z.re) * R / (4 * N))) *
        Complex.exp (-Real.pi * Complex.I * ((R : ℂ) * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ) - 2 * N *
            (2 * ((v 0 : ℂ) / 2 * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ) + (v 1 : ℂ) / 2) * z.re)) ^ 2 /
          (8 * (N : ℂ) ^ 2 * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ)))) *
      jacobiTheta₂_term (-n) (((R : ℂ) * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ) - 2 * N *
            (2 * ((v 0 : ℂ) / 2 * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ) + (v 1 : ℂ) / 2) * z.re)) /
          (8 * (N : ℂ) ^ 2 * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ)))
        (-1 / (8 * (N : ℂ) ^ 2 * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ))) =
    (Complex.exp (2 * Real.pi * Complex.I * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) *
            ((v 1 : ℂ) / 2 * (z.re ^ 2 + z.im ^ 2 : ℝ))) *
        Complex.exp (-Real.pi * (z.im ^ 2 / τ.im : ℝ) * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) ^ 2)) *
      (Complex.exp (2 * Real.pi * Complex.I * (-((R : ℂ) * (n : ℂ) / (8 * (N : ℂ) ^ 2)))) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * ((n : ℂ) / (4 * N)) ^ 2 -
          2 * Real.pi * Complex.I * (2 * ((v 1 : ℂ) / 2 * (τ : ℂ) + ((-v 0 : ℤ) : ℂ) / 2) * z.re) *
            ((n : ℂ) / (4 * N)))) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hb : (τ.im : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hht : (τ : ℂ) - 2 * (τ.im : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    have h2 := τ.im_pos
    have : (τ : ℂ).im = τ.im := rfl
    simp_all
    linarith
  simp only [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  have e := expo_algebra (Real.pi : ℂ) Complex.I (τ : ℂ) (τ.im : ℂ) (z.re : ℂ) (z.im : ℂ) (N : ℂ)
    (v 0 : ℂ) (v 1 : ℂ) (R : ℂ) (n : ℂ) hτ hb hN hht
  rw [TernaryThetaFourierInversion.inverted_coe]
  push_cast
  rw [show ((TernaryThetaFourierInversion.inverted τ).im : ℂ) = _ from im_inverted_cast τ]
  linear_combination e

theorem tsum_dual_match (A B Z T0 : ℂ) (g : ℤ → ℂ) (h : ∀ n, A * jacobiTheta₂_term (-n) Z T0 = B * g n) :
    A * ∑' m, jacobiTheta₂_term m Z T0 = B * ∑' n, g n := by
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (Equiv.neg ℤ).tsum_eq (fun x => A * jacobiTheta₂_term x Z T0)]
  exact tsum_congr h

theorem final_alg (Y F1 sF K GA c0 d S GB T : ℂ) (h : GA * (c0 * d) * S = GB * T) :
    Y * (F1 * GA) * (c0 * (sF * K * d) * S) = sF * (Y * GB * F1 * K * T) := by
  linear_combination (Y * F1 * sF * K) * h

/-- **`S`-law of a Poisson class.** -/
theorem classKernel_inverted (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) :
    classKernel N r z (TernaryThetaFourierInversion.inverted τ) v =
      TernaryThetaRectangularEvenPoisson.normalizedSFactor (width N) (period N) τ *
        ∑ s : Residues (width N) (period N),
          star (TernaryThetaRectangularVectorPhase.sPhase (width N) (period N) r s) *
            classKernel N s z τ ![v 1, -v 0] := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hsum : ∀ (k : ℤ), ∑ j : ZMod (period N), Complex.exp (2 * Real.pi * Complex.I *
      ((k : ℂ) * (j.val : ℂ) / (4 * N))) = if (4 * (N : ℤ)) ∣ k then (4 * (N : ℂ)) else 0 := by
    intro k
    have h4 : ((period N : ℕ) : ℤ) = 4 * (N : ℤ) := by simp [period]
    have h4' : ((period N : ℕ) : ℂ) = 4 * (N : ℂ) := by simp [period]
    have := sum_zmod_exp (period N) k
    rw [h4', h4] at this
    exact this
  rw [rhs_reduce, hsum]
  by_cases hd : (4 * (N : ℤ)) ∣ v 0 - (r.2.2.val : ℤ)
  · rw [classKernel_eq_of_dvd N r z _ v hd, if_pos hd]
    have hA := A_poisson N (r.1.val : ℤ) (((TernaryThetaFourierInversion.inverted τ : ℍ)) : ℂ)
      (2 * ((v 0 : ℂ) / 2 * ((TernaryThetaFourierInversion.inverted τ : ℍ) : ℂ) + (v 1 : ℂ) / 2) * z.re)
    simp only [Int.cast_natCast] at hA
    rw [hA, ← normalizedSFactor_mul N τ, phase_eq_residues]
    have hm : ∀ n : ℤ, _ := fun n => term_match N (r.1.val : ℤ) z τ v n
    simp only [Int.cast_natCast] at hm
    have hmain := tsum_dual_match _ _ _ _ _ hm
    exact final_alg _ _ _ _ _ _ _ _ _ _ hmain
  · rw [classKernel_eq_zero_of_not_dvd N r z _ v hd, if_neg hd]
    simp

end DirichletWeylBound.POS.Unit.Xi
