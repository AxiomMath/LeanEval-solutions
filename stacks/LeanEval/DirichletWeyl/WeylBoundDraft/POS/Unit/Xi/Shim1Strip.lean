module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ S3b: the strip integral of the zero-mode term (BLUEPRINT-POS-R7.md §1; POS-SHIM1 §2–§3)

After Weil-covariance unfolding (S3a, `Shim1Cov.lean`) the `x`-frequency-1 coefficient is
`2 ∫₀^∞ ∫₀^1 P(u+iv) du dv/v²` with the `C = 0` term `P` (`zeroModeP`).  This file computes that integral:
`u`-integration extracts `conj(uCoeff (1/n²) g_{s(n,j)} v)` and the substitution `v ↦ n²v` removes `n` from the
Gaussian and produces the weight `n⁻¹` (`strip_integral`).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open scoped Classical

/-- The weight `√v e^{−2πv} e^{−πy²/(4v)} / v²` of the unfolded integral. -/
def shimWeight (y v : ℝ) : ℝ :=
  Real.sqrt v * Real.exp (-2 * Real.pi * v) * Real.exp (-Real.pi * y ^ 2 / (4 * v)) / v ^ 2

variable (N : ℕ) [NeZero N]

/-- The `(n,j)` summand of the `C = 0`, `x`-frequency-1 term `P(τ)` (even parity), `τ = u + iv`:
`√v · y · conj(G s(n,j) τ) · e(nj/4N) · e(τ/n²) · exp(−π n² y²/(4v))`. -/
def zeroModeTerm (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ) (n : ℕ) (j : ZMod (period N))
    (u v : ℝ) : ℂ :=
  ((Real.sqrt v * y : ℝ) : ℂ) * star (G (firstFamily N n j) (UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ))) *
    e ((n : ℝ) * (j.val : ℝ) / (4 * N)) *
    Complex.exp (2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2) *
    ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * y ^ 2 / (4 * v)) : ℝ) : ℂ)

/-- The `C = 0`, `x`-frequency-1 term `P(u+iv)` of the covariance-unfolded integrand. -/
def zeroModeP (G : Residues (width N) (period N) → ℍ → ℂ) (y u v : ℝ) : ℂ :=
  ∑ n ∈ (4 * N).divisors, ∑ j : ZMod (period N), zeroModeTerm N G y n j u v

/-- Pointwise `u`-integration of one summand against `1/v²`: extracts `conj(uCoeff (1/n²) g v)`. -/
theorem zeroModeTerm_uIntegral (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ) (n : ℕ) (j : ZMod (period N))
    (v : ℝ) (hv : 0 < v) :
    ∫ u in Ioc (0 : ℝ) 1, zeroModeTerm N G y n j u v / (v : ℂ) ^ 2 =
      ((Real.sqrt v * y / v ^ 2 * Real.exp (-2 * Real.pi * v / (n : ℝ) ^ 2) *
          Real.exp (-Real.pi * (n : ℝ) ^ 2 * y ^ 2 / (4 * v)) : ℝ) : ℂ) *
        e ((n : ℝ) * (j.val : ℝ) / (4 * N)) *
        star (uCoeff (1 / (n : ℝ) ^ 2) (G (firstFamily N n j)) v) := by
  unfold uCoeff
  rw [Complex.star_def, ← integral_conj, mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  simp only [zeroModeTerm, Complex.star_def, map_mul]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2) =
      (starRingEnd ℂ) (e (-(1 / (n : ℝ) ^ 2) * u)) * ((Real.exp (-2 * Real.pi * v / (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    have hexp : 2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2 =
        (starRingEnd ℂ) (((2 * Real.pi * (-(1 / (n : ℝ) ^ 2) * u) : ℝ) : ℂ) * Complex.I) +
          ((-2 * Real.pi * v / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      have hz : (⟨u, v⟩ : ℂ) = (u : ℂ) + (v : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [hz]
      push_cast
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      simp only [map_neg, map_pow, map_inv₀, map_ofNat, Complex.conj_natCast, map_div₀, map_one]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hexp, Complex.exp_add]
    simp only [e, Complex.exp_conj, Complex.ofReal_exp]
  rw [h1]
  simp only [Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
  have : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp


/-- The `v`-integrand of one summand after the `u`-integration. -/
def stripK (n y : ℝ) (c : ℂ) (U : ℝ → ℂ) (v : ℝ) : ℂ :=
  ((Real.sqrt v * y / v ^ 2 * Real.exp (-2 * Real.pi * v / n ^ 2) *
          Real.exp (-Real.pi * n ^ 2 * y ^ 2 / (4 * v)) : ℝ) : ℂ) * c * star (U v)

theorem stripK_comp (n y : ℝ) (hn : 0 < n) (c : ℂ) (U : ℝ → ℂ) (w : ℝ) (hw : 0 < w) :
    stripK n y c U (n ^ 2 * w) = ((y * (n ^ 3)⁻¹ : ℝ) : ℂ) * ((shimWeight y w : ℂ) * (c * star (U (n ^ 2 * w)))) := by
  have hs : Real.sqrt (n ^ 2 * w) = n * Real.sqrt w := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
  have h1 : -2 * Real.pi * (n ^ 2 * w) / n ^ 2 = -2 * Real.pi * w := by field_simp
  have h2 : -Real.pi * n ^ 2 * y ^ 2 / (4 * (n ^ 2 * w)) = -Real.pi * y ^ 2 / (4 * w) := by field_simp
  unfold stripK shimWeight
  rw [hs, h1, h2]
  have : (n : ℝ) ≠ 0 := hn.ne'
  have : w ≠ 0 := hw.ne'
  push_cast
  field_simp

theorem stripK_integral (n y : ℝ) (hn : 0 < n) (c : ℂ) (U : ℝ → ℂ) :
    ∫ v in Ioi (0 : ℝ), stripK n y c U v =
      ((y * n⁻¹ : ℝ) : ℂ) * ∫ w in Ioi (0 : ℝ), (shimWeight y w : ℂ) * (c * star (U (n ^ 2 * w))) := by
  have hb : 0 < n ^ 2 := by positivity
  have h := integral_comp_mul_left_Ioi (fun v => stripK n y c U v) 0 hb
  rw [mul_zero] at h
  have h2 : ∫ x in Ioi (0 : ℝ), stripK n y c U (n ^ 2 * x) =
      ((y * (n ^ 3)⁻¹ : ℝ) : ℂ) * ∫ w in Ioi (0 : ℝ), (shimWeight y w : ℂ) * (c * star (U (n ^ 2 * w))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun w hw => stripK_comp n y hn c U w hw
  rw [h2] at h
  have h3 : ∫ x in Ioi (0 : ℝ), stripK n y c U x = (n ^ 2 : ℝ) • ((n ^ 2 : ℝ)⁻¹ • ∫ x in Ioi (0 : ℝ), stripK n y c U x) := by
    rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  rw [h3, ← h, Complex.real_smul]
  have : (n : ℝ) ≠ 0 := hn.ne'
  generalize (∫ w in Ioi (0 : ℝ), (shimWeight y w : ℂ) * (c * star (U (n ^ 2 * w)))) = I
  push_cast
  field_simp


/-- **S3b (strip integral).**  Under integrability of the summands on the strip `(0,1] × (0,∞)` (with the measure
`du dv/v²`), `∫₀^∞ ∫₀^1 P(u+iv) du dv/v² = y ∫₀^∞ shimWeight(y,v) conj(Ξ(G,v)) dv` (even parity). -/
theorem strip_integral (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ) (hy : 0 < y)
    (hint : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      IntegrableOn (fun p : ℝ × ℝ => zeroModeTerm N G y n j p.1 p.2 / (p.2 : ℂ) ^ 2)
        (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) :
    ∫ v in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1, zeroModeP N G y u v / (v : ℂ) ^ 2 =
      (y : ℂ) * ∫ v in Ioi (0 : ℝ), (shimWeight y v : ℂ) * star (Xi N false G v) := by
  -- Fubini data
  have hint' : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      Integrable (fun p : ℝ × ℝ => zeroModeTerm N G y n j p.1 p.2 / (p.2 : ℂ) ^ 2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    intro n hn j
    rw [Measure.prod_restrict]
    exact hint n hn j
  have hA : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      IntegrableOn (fun v : ℝ => ∫ u in Ioc (0 : ℝ) 1, zeroModeTerm N G y n j u v / (v : ℂ) ^ 2) (Ioi (0 : ℝ)) :=
    fun n hn j => (hint' n hn j).integral_prod_right
  have hae : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      Integrable (fun u => zeroModeTerm N G y n j u v / (v : ℂ) ^ 2) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [Filter.eventually_all_finset]
    intro n hn
    rw [Filter.eventually_all]
    intro j
    exact (hint' n hn j).prod_left_ae
  -- step 1
  have step1 : ∫ v in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1, zeroModeP N G y u v / (v : ℂ) ^ 2 =
      ∫ v in Ioi (0 : ℝ), ∑ n ∈ (4 * N).divisors, ∑ j : ZMod (period N),
        ∫ u in Ioc (0 : ℝ) 1, zeroModeTerm N G y n j u v / (v : ℂ) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with v hv
    simp only [zeroModeP, Finset.sum_div]
    rw [integral_finset_sum _ (fun n hn => integrable_finset_sum _ (fun j _ => hv n hn j))]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact integral_finset_sum _ (fun j _ => hv n hn j)
  rw [step1, integral_finset_sum _ (fun n hn => integrable_finset_sum _ (fun j _ => hA n hn j))]
  -- RHS
  have hpos : ∀ n ∈ (4 * N).divisors, (0 : ℝ) < n := fun n hn =>
    Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hn)
  let U : ℕ → ZMod (period N) → ℝ → ℂ := fun n j => uCoeff (1 / (n : ℝ) ^ 2) (G (firstFamily N n j))
  let c : ℕ → ZMod (period N) → ℂ := fun n j => e ((n : ℝ) * (j.val : ℝ) / (4 * N))
  have hK : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      ∫ v in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1, zeroModeTerm N G y n j u v / (v : ℂ) ^ 2 =
        ∫ v in Ioi (0 : ℝ), stripK n y (c n j) (U n j) v := by
    intro n hn j
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [stripK]
    exact zeroModeTerm_uIntegral N G y n j v hv
  have hKint : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      IntegrableOn (fun v => stripK n y (c n j) (U n j) v) (Ioi (0 : ℝ)) := by
    intro n hn j
    refine IntegrableOn.congr_fun (hA n hn j) (fun v hv => ?_) measurableSet_Ioi
    exact zeroModeTerm_uIntegral N G y n j v hv
  have hWint : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      IntegrableOn (fun w => (shimWeight y w : ℂ) * (c n j * star (U n j ((n : ℝ) ^ 2 * w)))) (Ioi (0 : ℝ)) := by
    intro n hn j
    have h1 := (integrableOn_Ioi_comp_mul_left_iff (fun v => stripK n y (c n j) (U n j) v) 0
      (pow_pos (hpos n hn) 2)).mpr (by simpa using hKint n hn j)
    have h2 := IntegrableOn.congr_fun h1 (fun w hw => stripK_comp n y (hpos n hn) (c n j) (U n j) w hw) measurableSet_Ioi
    have hne : ((y * ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      have := hpos n hn
      exact_mod_cast (by positivity : y * ((n : ℝ) ^ 3)⁻¹ ≠ 0)
    have := h2.const_mul (((y * ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ)⁻¹)
    refine IntegrableOn.congr_fun this (fun w hw => ?_) measurableSet_Ioi
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hstar_e : ∀ x : ℝ, star (e (-x)) = e x := by
    intro x
    simp only [e, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have hXi : ∀ w : ℝ, (shimWeight y w : ℂ) * star (Xi N false G w) =
      ∑ n ∈ (4 * N).divisors, ∑ j : ZMod (period N),
        (((n : ℝ)⁻¹ : ℝ) : ℂ) * ((shimWeight y w : ℂ) * (c n j * star (U n j ((n : ℝ) ^ 2 * w)))) := by
    intro w
    simp only [Xi, xiExp, Real.rpow_neg_one, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hstar_e ((n : ℝ) * (j.val : ℝ) / (4 * N))
    simp only [Complex.star_def] at this
    simp only [c, U, this]
    ring
  simp_rw [hXi]
  rw [integral_finset_sum (4 * N).divisors (fun n hn => integrable_finset_sum Finset.univ (fun j _ => (hWint n hn j).const_mul _))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [integral_finset_sum Finset.univ (fun j _ => hA n hn j),
    integral_finset_sum Finset.univ (fun j _ => (hWint n hn j).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hK n hn j, stripK_integral n y (hpos n hn), integral_const_mul]
  push_cast
  ring

/-! ### Odd parity (R7 §4; POS-SHIM1 §11) -/

/-- The weight `e^{−2πv} e^{−πy²/(4v)} / v^{5/2}` of the odd unfolded integral (R7 §4: the even weight `√v/v²` with the
extra Poisson factor `n/v`, see `oddExp`). -/
def shimWeightOdd (y v : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * v) * Real.exp (-Real.pi * y ^ 2 / (4 * v)) / (v ^ 2 * Real.sqrt v)

/-- The `(n,j)` summand of the odd `C = 0`, `x`-frequency-1 term (the extra Poisson factor `−i k y²/v`, `k = n/2`,
absorbed with the weight `v^{-1/2}`): `−i · (n y²/√v) · conj(G s(n,j) τ) · e(nj/4N) · e(τ/n²) · exp(−π n² y²/(4v))`. -/
def zeroModeTermOdd (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ) (n : ℕ) (j : ZMod (period N))
    (u v : ℝ) : ℂ :=
  -Complex.I * ((n * y ^ 2 / Real.sqrt v : ℝ) : ℂ) * star (G (firstFamily N n j) (UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ))) *
    e ((n : ℝ) * (j.val : ℝ) / (4 * N)) *
    Complex.exp (2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2) *
    ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * y ^ 2 / (4 * v)) : ℝ) : ℂ)

/-- The odd `C = 0`, `x`-frequency-1 term. -/
def zeroModePOdd (G : Residues (width N) (period N) → ℍ → ℂ) (y u v : ℝ) : ℂ :=
  ∑ n ∈ (4 * N).divisors, ∑ j : ZMod (period N), zeroModeTermOdd N G y n j u v

theorem zeroModeTermOdd_uIntegral (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ) (n : ℕ) (j : ZMod (period N))
    (v : ℝ) (hv : 0 < v) :
    ∫ u in Ioc (0 : ℝ) 1, zeroModeTermOdd N G y n j u v / (v : ℂ) ^ 2 =
      -Complex.I * ((n * y ^ 2 / (v ^ 2 * Real.sqrt v) * Real.exp (-2 * Real.pi * v / (n : ℝ) ^ 2) *
          Real.exp (-Real.pi * (n : ℝ) ^ 2 * y ^ 2 / (4 * v)) : ℝ) : ℂ) *
        e ((n : ℝ) * (j.val : ℝ) / (4 * N)) *
        star (uCoeff (1 / (n : ℝ) ^ 2) (G (firstFamily N n j)) v) := by
  unfold uCoeff
  rw [Complex.star_def, ← integral_conj, mul_assoc, mul_assoc (-Complex.I), ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  simp only [zeroModeTermOdd, Complex.star_def, map_mul]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2) =
      (starRingEnd ℂ) (e (-(1 / (n : ℝ) ^ 2) * u)) * ((Real.exp (-2 * Real.pi * v / (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    have hexp : 2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2 =
        (starRingEnd ℂ) (((2 * Real.pi * (-(1 / (n : ℝ) ^ 2) * u) : ℝ) : ℂ) * Complex.I) +
          ((-2 * Real.pi * v / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      have hz : (⟨u, v⟩ : ℂ) = (u : ℂ) + (v : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [hz]
      push_cast
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      simp only [map_neg, map_pow, map_inv₀, map_ofNat, Complex.conj_natCast, map_div₀, map_one]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hexp, Complex.exp_add]
    simp only [e, Complex.exp_conj, Complex.ofReal_exp]
  rw [h1]
  simp only [Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
  have : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have : (Real.sqrt v : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hv).ne'
  field_simp

/-- The `v`-integrand of one odd summand after the `u`-integration. -/
def stripKOdd (n y : ℝ) (c : ℂ) (U : ℝ → ℂ) (v : ℝ) : ℂ :=
  ((n * y ^ 2 / (v ^ 2 * Real.sqrt v) * Real.exp (-2 * Real.pi * v / n ^ 2) *
          Real.exp (-Real.pi * n ^ 2 * y ^ 2 / (4 * v)) : ℝ) : ℂ) * c * star (U v)

theorem stripKOdd_comp (n y : ℝ) (hn : 0 < n) (c : ℂ) (U : ℝ → ℂ) (w : ℝ) (hw : 0 < w) :
    stripKOdd n y c U (n ^ 2 * w) = ((y ^ 2 * (n ^ 4)⁻¹ : ℝ) : ℂ) * ((shimWeightOdd y w : ℂ) * (c * star (U (n ^ 2 * w)))) := by
  have hs : Real.sqrt (n ^ 2 * w) = n * Real.sqrt w := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
  have h1 : -2 * Real.pi * (n ^ 2 * w) / n ^ 2 = -2 * Real.pi * w := by field_simp
  have h2 : -Real.pi * n ^ 2 * y ^ 2 / (4 * (n ^ 2 * w)) = -Real.pi * y ^ 2 / (4 * w) := by field_simp
  unfold stripKOdd shimWeightOdd
  rw [hs, h1, h2]
  have : (n : ℝ) ≠ 0 := hn.ne'
  have : w ≠ 0 := hw.ne'
  have : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  push_cast
  field_simp

theorem stripKOdd_integral (n y : ℝ) (hn : 0 < n) (c : ℂ) (U : ℝ → ℂ) :
    ∫ v in Ioi (0 : ℝ), stripKOdd n y c U v =
      ((y ^ 2 * (n ^ 2)⁻¹ : ℝ) : ℂ) * ∫ w in Ioi (0 : ℝ), (shimWeightOdd y w : ℂ) * (c * star (U (n ^ 2 * w))) := by
  have hb : 0 < n ^ 2 := by positivity
  have h := integral_comp_mul_left_Ioi (fun v => stripKOdd n y c U v) 0 hb
  rw [mul_zero] at h
  have h2 : ∫ x in Ioi (0 : ℝ), stripKOdd n y c U (n ^ 2 * x) =
      ((y ^ 2 * (n ^ 4)⁻¹ : ℝ) : ℂ) * ∫ w in Ioi (0 : ℝ), (shimWeightOdd y w : ℂ) * (c * star (U (n ^ 2 * w))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun w hw => stripKOdd_comp n y hn c U w hw
  rw [h2] at h
  have h3 : ∫ x in Ioi (0 : ℝ), stripKOdd n y c U x = (n ^ 2 : ℝ) • ((n ^ 2 : ℝ)⁻¹ • ∫ x in Ioi (0 : ℝ), stripKOdd n y c U x) := by
    rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  rw [h3, ← h, Complex.real_smul]
  have : (n : ℝ) ≠ 0 := hn.ne'
  generalize (∫ w in Ioi (0 : ℝ), (shimWeightOdd y w : ℂ) * (c * star (U (n ^ 2 * w)))) = I
  push_cast
  field_simp

/-- **S3b-odd (strip integral).**  Odd analogue of `strip_integral`:
`∫₀^∞ ∫₀^1 P_odd(u+iv) du dv/v² = −i y² ∫₀^∞ shimWeightOdd(y,v) conj(Ξ_odd(G,v)) dv`. -/
theorem strip_integral_odd (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ) (hy : 0 < y)
    (hint : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      IntegrableOn (fun p : ℝ × ℝ => zeroModeTermOdd N G y n j p.1 p.2 / (p.2 : ℂ) ^ 2)
        (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) :
    ∫ v in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1, zeroModePOdd N G y u v / (v : ℂ) ^ 2 =
      -Complex.I * (y : ℂ) ^ 2 * ∫ v in Ioi (0 : ℝ), (shimWeightOdd y v : ℂ) * star (Xi N true G v) := by
  -- Fubini data
  have hint' : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      Integrable (fun p : ℝ × ℝ => zeroModeTermOdd N G y n j p.1 p.2 / (p.2 : ℂ) ^ 2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    intro n hn j
    rw [Measure.prod_restrict]
    exact hint n hn j
  have hA : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      IntegrableOn (fun v : ℝ => ∫ u in Ioc (0 : ℝ) 1, zeroModeTermOdd N G y n j u v / (v : ℂ) ^ 2) (Ioi (0 : ℝ)) :=
    fun n hn j => (hint' n hn j).integral_prod_right
  have hae : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      Integrable (fun u => zeroModeTermOdd N G y n j u v / (v : ℂ) ^ 2) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [Filter.eventually_all_finset]
    intro n hn
    rw [Filter.eventually_all]
    intro j
    exact (hint' n hn j).prod_left_ae
  -- step 1
  have step1 : ∫ v in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1, zeroModePOdd N G y u v / (v : ℂ) ^ 2 =
      ∫ v in Ioi (0 : ℝ), ∑ n ∈ (4 * N).divisors, ∑ j : ZMod (period N),
        ∫ u in Ioc (0 : ℝ) 1, zeroModeTermOdd N G y n j u v / (v : ℂ) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with v hv
    simp only [zeroModePOdd, Finset.sum_div]
    rw [integral_finset_sum _ (fun n hn => integrable_finset_sum _ (fun j _ => hv n hn j))]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact integral_finset_sum _ (fun j _ => hv n hn j)
  rw [step1, integral_finset_sum _ (fun n hn => integrable_finset_sum _ (fun j _ => hA n hn j))]
  -- RHS
  have hpos : ∀ n ∈ (4 * N).divisors, (0 : ℝ) < n := fun n hn =>
    Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hn)
  let U : ℕ → ZMod (period N) → ℝ → ℂ := fun n j => uCoeff (1 / (n : ℝ) ^ 2) (G (firstFamily N n j))
  let c : ℕ → ZMod (period N) → ℂ := fun n j => -Complex.I * e ((n : ℝ) * (j.val : ℝ) / (4 * N))
  have hK : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      ∫ v in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1, zeroModeTermOdd N G y n j u v / (v : ℂ) ^ 2 =
        ∫ v in Ioi (0 : ℝ), stripKOdd n y (c n j) (U n j) v := by
    intro n hn j
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [stripKOdd, c, U]
    rw [zeroModeTermOdd_uIntegral N G y n j v hv]
    ring
  have hKint : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      IntegrableOn (fun v => stripKOdd n y (c n j) (U n j) v) (Ioi (0 : ℝ)) := by
    intro n hn j
    refine IntegrableOn.congr_fun (hA n hn j) (fun v hv => ?_) measurableSet_Ioi
    simp only [stripKOdd, c, U]
    rw [zeroModeTermOdd_uIntegral N G y n j v hv]
    ring
  have hWint : ∀ n ∈ (4 * N).divisors, ∀ j : ZMod (period N),
      IntegrableOn (fun w => (shimWeightOdd y w : ℂ) * (c n j * star (U n j ((n : ℝ) ^ 2 * w)))) (Ioi (0 : ℝ)) := by
    intro n hn j
    have h1 := (integrableOn_Ioi_comp_mul_left_iff (fun v => stripKOdd n y (c n j) (U n j) v) 0
      (pow_pos (hpos n hn) 2)).mpr (by simpa using hKint n hn j)
    have h2 := IntegrableOn.congr_fun h1 (fun w hw => stripKOdd_comp n y (hpos n hn) (c n j) (U n j) w hw) measurableSet_Ioi
    have hne : ((y ^ 2 * ((n : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      have := hpos n hn
      exact_mod_cast (by positivity : y ^ 2 * ((n : ℝ) ^ 4)⁻¹ ≠ 0)
    have := h2.const_mul (((y ^ 2 * ((n : ℝ) ^ 4)⁻¹ : ℝ) : ℂ)⁻¹)
    refine IntegrableOn.congr_fun this (fun w hw => ?_) measurableSet_Ioi
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hstar_e : ∀ x : ℝ, star (e (-x)) = e x := by
    intro x
    simp only [e, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have hXi : ∀ w : ℝ, -Complex.I * ((shimWeightOdd y w : ℂ) * star (Xi N true G w)) =
      ∑ n ∈ (4 * N).divisors, ∑ j : ZMod (period N),
        ((((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ((shimWeightOdd y w : ℂ) * (c n j * star (U n j ((n : ℝ) ^ 2 * w)))) := by
    intro w
    simp only [Xi, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hexp : ((n : ℝ) ^ xiExp true) = ((n : ℝ) ^ 2)⁻¹ := by
      simp only [xiExp, oddExp]
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
      norm_cast
    rw [hexp]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hstar_e ((n : ℝ) * (j.val : ℝ) / (4 * N))
    simp only [Complex.star_def] at this
    simp only [c, U, this]
    ring
  have hR : -Complex.I * (y : ℂ) ^ 2 * ∫ v in Ioi (0 : ℝ), (shimWeightOdd y v : ℂ) * star (Xi N true G v) =
      (y : ℂ) ^ 2 * ∫ v in Ioi (0 : ℝ), -Complex.I * ((shimWeightOdd y v : ℂ) * star (Xi N true G v)) := by
    rw [integral_const_mul]; ring
  rw [hR]
  simp_rw [hXi]
  rw [integral_finset_sum (4 * N).divisors (fun n hn => integrable_finset_sum Finset.univ (fun j _ => (hWint n hn j).const_mul _))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [integral_finset_sum Finset.univ (fun j _ => hA n hn j),
    integral_finset_sum Finset.univ (fun j _ => (hWint n hn j).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hK n hn j, stripKOdd_integral n y (hpos n hn), integral_const_mul]
  push_cast
  ring

end DirichletWeylBound.POS.Unit.Xi
