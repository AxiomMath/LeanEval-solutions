module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.GreenFdoU
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.MultiplierSquare
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Shim1Strip
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

/-!
# Growth of the projected even Shintani lift on all of `ℍ` (S3a-iv input)

`G = shintaniVecU false F` satisfies the Weil `T`/`S` laws, with `‖S-multiplier‖² = |τ|`, hence
`Ψ(τ) = ‖G(τ)‖² √(Im τ)` is `SL₂(ℤ)`-invariant; with the rapid decay on `Im τ ≥ 1/2` this gives
`‖G_r(τ)‖² √(Im τ) ≤ B` on all of `ℍ`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Unit
open UpperHalfPlane TernaryThetaAffineSourceUnitary MeasureTheory Set
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open DirichletWeylBound.POS.Unit.Xi (zeroModeTerm zeroModeTermOdd firstFamily)

variable {q : ℕ} [NeZero q]

/-- The invariant `Ψ(τ) = ‖G(τ)‖² √(Im τ)` of the projected even lift. -/
def liftPsi (F : ℍ → ℂ) (τ : ℍ) : ℝ :=
  normSq (fun s => shintaniVecU (q := q) false F s τ) * Real.sqrt τ.im

lemma liftPsi_T {F : ℍ → ℂ} (τ : ℍ) :
    liftPsi (q := q) F (ModularGroup.T • τ) = liftPsi (q := q) F τ := by
  have h : ModularGroup.T • τ = TernaryThetaCosetTranslation.translate τ := by
    rw [UpperHalfPlane.modular_T_smul]
    ext; simp [TernaryThetaCosetTranslation.translate, add_comm]
  unfold liftPsi
  rw [h]
  have : (fun s => shintaniVecU (q := q) false F s (TernaryThetaCosetTranslation.translate τ)) =
      TernaryThetaAffineSourceSpace.T (q*q) (fun s => shintaniVecU (q := q) false F s τ) :=
    funext fun s => shintaniVecU_T false F s τ
  rw [this, T_normSq]
  simp

lemma liftPsi_S {F : ℍ → ℂ} (hcont : Continuous F) (hd : TernaryThetaDomainPairing.AllCuspDecay F) (τ : ℍ) :
    liftPsi (q := q) F (ModularGroup.S • τ) = liftPsi (q := q) F τ := by
  have h : ModularGroup.S • τ = TernaryThetaFourierInversion.inverted τ := by
    rw [UpperHalfPlane.modular_S_smul]; rfl
  unfold liftPsi
  rw [h]
  set U : VecIndex q → ℂ := fun s => shintaniVecU (q := q) false F s τ with hU
  have hG : (fun s => shintaniVecU (q := q) false F s (TernaryThetaFourierInversion.inverted τ)) =
      (POS.Equiv.sFactor (q*q) false τ * (normalizer (q*q) : ℂ)) • unitaryS (q*q) U := by
    funext s
    rw [shintaniVecU_S false hcont hd s τ]
    simp only [unitaryS, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    have : (normalizer (q*q) : ℂ) ≠ 0 := by exact_mod_cast (normalizer_pos (q*q)).ne'
    field_simp
    rfl
  have hnorm : ‖POS.Equiv.sFactor (q*q) false τ * (normalizer (q*q) : ℂ)‖ ^ 2 = ‖(τ : ℂ)‖ := by
    have := congrArg norm (POS.Equiv.sFactor_even_sq (q*q) τ)
    simpa [norm_pow] using this
  have hns : normSq ((POS.Equiv.sFactor (q*q) false τ * (normalizer (q*q) : ℂ)) • unitaryS (q*q) U) =
      ‖(τ : ℂ)‖ * normSq U := by
    unfold normSq
    have e : ∀ i, ‖((POS.Equiv.sFactor (q*q) false τ * (normalizer (q*q) : ℂ)) • unitaryS (q*q) U) i‖ ^ 2 =
        ‖POS.Equiv.sFactor (q*q) false τ * (normalizer (q*q) : ℂ)‖ ^ 2 * ‖unitaryS (q*q) U i‖ ^ 2 := by
      intro i; rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    simp only [e]
    rw [← Finset.mul_sum, hnorm]
    have := unitaryS_normSq (q*q) U
    unfold normSq at this
    rw [this]
  rw [hG, hns, POS.Equiv.sqrt_im_inverted]
  have hρ : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr τ.ne_zero
  field_simp

/-- `Ψ` is invariant under all of `SL₂(ℤ)`. -/
lemma liftPsi_smul {F : ℍ → ℂ} (hcont : Continuous F) (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    liftPsi (q := q) F (g • τ) = liftPsi (q := q) F τ := by
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
    { carrier := {g | ∀ τ : ℍ, liftPsi (q := q) F (g • τ) = liftPsi (q := q) F τ}
      mul_mem' := by
        intro a b ha hb τ
        simp only [Set.mem_setOf_eq] at *
        rw [mul_smul, ha, hb]
      one_mem' := by intro τ; simp
      inv_mem' := by
        intro a ha τ
        simp only [Set.mem_setOf_eq] at *
        rw [← ha (a⁻¹ • τ), smul_inv_smul] }
  have hT : ModularGroup.T ∈ H := fun τ => liftPsi_T τ
  have hS : ModularGroup.S ∈ H := fun τ => liftPsi_S hcont hd τ
  have : H = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hS
    · exact hT
  have hg : g ∈ H := this ▸ Subgroup.mem_top g
  exact hg τ

/-- **Growth of the projected lift on all of `ℍ`:** `‖G_r(τ)‖² √(Im τ) ≤ B`. -/
theorem shintaniVecU_growth {F : ℍ → ℂ} (hF : POS.RegularRep q F) :
    ∃ B : ℝ, ∀ (r : VecIndex q) (τ : ℍ), ‖shintaniVecU (q := q) false F r τ‖ ^ 2 * Real.sqrt τ.im ≤ B := by
  -- bound on Im ≥ 1/2
  have h0 : ∀ r : VecIndex q, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → ‖shintaniVecU (q := q) false F r τ‖ ≤ C := by
    intro r
    obtain ⟨C, hC, h⟩ := shintaniVecU_rapid false hF r 0
    exact ⟨C, hC, fun τ hτ => by simpa using h τ hτ⟩
  have h1 : ∀ r : VecIndex q, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im * ‖shintaniVecU (q := q) false F r τ‖ ≤ C := by
    intro r
    obtain ⟨C, hC, h⟩ := shintaniVecU_rapid false hF r 1
    exact ⟨C, hC, fun τ hτ => by simpa using h τ hτ⟩
  choose C0 hC0 hC0b using h0
  choose C1 hC1 hC1b using h1
  -- Ψ bound on im ≥ 1/2
  have hfd : ∀ τ : ℍ, 1/2 ≤ τ.im → liftPsi (q := q) F τ ≤ ∑ r, (C0 r ^ 2 + C1 r * C0 r) := by
    intro τ hτ
    unfold liftPsi normSq
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    have ha := hC0b r τ hτ
    have hb := hC1b r τ hτ
    set a := ‖shintaniVecU (q := q) false F r τ‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have hv := τ.im_pos
    have hsq : Real.sqrt τ.im ≤ 1 + τ.im := by
      nlinarith [Real.sq_sqrt hv.le, Real.sqrt_nonneg τ.im, sq_nonneg (Real.sqrt τ.im - 1)]
    calc a ^ 2 * Real.sqrt τ.im ≤ a ^ 2 * (1 + τ.im) := by gcongr
      _ = a ^ 2 + (τ.im * a) * a := by ring
      _ ≤ C0 r ^ 2 + C1 r * C0 r := by
        have : a ^ 2 ≤ C0 r ^ 2 := pow_le_pow_left₀ ha0 ha 2
        have : (τ.im * a) * a ≤ C1 r * C0 r :=
          mul_le_mul hb ha ha0 (hC1 r)
        linarith
  refine ⟨∑ r, (C0 r ^ 2 + C1 r * C0 r) + 0, fun r τ => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have him : 1/2 ≤ (g • τ).im := by
    have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
    nlinarith [(g • τ).im_pos]
  have hΨ := hfd _ him
  rw [liftPsi_smul hF.continuous hF.decay g τ] at hΨ
  refine le_trans ?_ (by linarith : _ ≤ _)
  refine le_trans ?_ hΨ
  unfold liftPsi normSq
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact Finset.single_le_sum (f := fun s => ‖shintaniVecU (q := q) false F s τ‖ ^ 2)
    (fun s _ => sq_nonneg _) (Finset.mem_univ r)

/-- Dominating function for the zero-mode summand (`1/v²` density included). -/
def zeroDom (y B a c v : ℝ) : ℝ :=
  y * (Real.sqrt v + B) * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2

lemma zeroDom_integrableOn {y B a c : ℝ} (hy : 0 < y) (hB : 0 ≤ B) (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (zeroDom y B a c) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable (zeroDom y B a c) := by unfold zeroDom; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · -- bounded on (0,1]
    refine Measure.integrableOn_of_bounded (M := y * (1 + B) * (2 / c ^ 2)) (by simp)
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun v hv => ?_)
    obtain ⟨hv0, hv1⟩ := hv
    have hs : Real.sqrt v ≤ 1 := by rw [Real.sqrt_le_one]; exact hv1
    have he1 : Real.exp (-a * v) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    have hq := Real.quadratic_le_exp_of_nonneg (x := c / v) (by positivity)
    have he2 : Real.exp (-c / v) ≤ 2 * v ^ 2 / c ^ 2 := by
      have : Real.exp (-c / v) = (Real.exp (c / v))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      rw [this]
      have hpos : 0 < c / v := by positivity
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      calc (2 * v ^ 2 / c ^ 2)⁻¹ = (c / v) ^ 2 / 2 := by field_simp
        _ ≤ _ := by nlinarith
    unfold zeroDom
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : y * (Real.sqrt v + B) * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2 ≤
        y * (1 + B) * 1 * (2 * v ^ 2 / c ^ 2) / v ^ 2 := by
      gcongr
    refine h1.trans (le_of_eq ?_)
    field_simp
  · -- tail
    have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := a) (by norm_num)
      (by norm_num) ha
    simp only [Real.rpow_one] at hint
    refine Integrable.mono' ((hint.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (y * (1 + B)))
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun v hv => ?_)
    have hv1 : 1 < v := hv
    have hv0 : 0 < v := by linarith
    have hs : Real.sqrt v ≤ v := Real.sqrt_le_iff.2 ⟨hv0.le, by nlinarith⟩
    have he2 : Real.exp (-c / v) ≤ 1 := by rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hv0.le
    have hv2 : 1 ≤ v ^ 2 := by nlinarith
    unfold zeroDom
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (Real.sqrt v + B) ≤ (1 + B) * v := by nlinarith
    calc y * (Real.sqrt v + B) * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2
        ≤ y * ((1 + B) * v) * Real.exp (-a * v) * 1 / 1 := by
          gcongr
      _ = y * (1 + B) * (v * Real.exp (-a * v)) := by ring

/-- **Strip integrability of the zero-mode summands** (S3a-iv core, for a regular representative). -/
theorem zeroModeTerm_integrableOn_of_regular {F : ℍ → ℂ} (hF : POS.RegularRep q F) (y : ℝ) (hy : 0 < y) :
    ∀ n ∈ (4 * (q * q)).divisors, ∀ j : ZMod (period (q * q)),
      IntegrableOn (fun p : ℝ × ℝ => zeroModeTerm (q * q) (shintaniVecU false F) y n j p.1 p.2 / (p.2 : ℂ) ^ 2)
        (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
  intro n hn j
  have hn' := Nat.mem_divisors.1 hn
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; simp at hn'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨B0, hB0⟩ := shintaniVecU_growth hF
  set B := max B0 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  set a : ℝ := 2 * Real.pi / (n : ℝ) ^ 2 with ha
  set c : ℝ := Real.pi * (n : ℝ) ^ 2 * y ^ 2 / 4 with hc
  have ha0 : 0 < a := by positivity
  have hc0 : 0 < c := by positivity
  set r := firstFamily (q * q) n j
  set f : ℝ × ℝ → ℂ := fun p => zeroModeTerm (q * q) (shintaniVecU false F) y n j p.1 p.2 / (p.2 : ℂ) ^ 2 with hf
  have hGc : Continuous (shintaniVecU (q := q) false F r) := shintaniVecU_continuous false hF r
  have hmk : Measurable (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := Complex.measurableEquivRealProd.symm.measurable
  have hGm : Measurable (fun p : ℝ × ℝ => shintaniVecU (q := q) false F r (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ))) :=
    hGc.measurable.comp (CuspCoordinateMeasure.measurable_ofComplex.comp hmk)
  have hfm : Measurable f := by
    simp only [hf, zeroModeTerm]
    have hst := continuous_star.measurable.comp hGm
    have : Measurable (fun p : ℝ × ℝ => Complex.exp (2 * Real.pi * Complex.I * (⟨p.1, p.2⟩ : ℂ) / (n : ℂ) ^ 2)) := by
      fun_prop
    fun_prop
  refine Integrable.mono' (g := fun p : ℝ × ℝ => zeroDom y B a c p.2) ?_ hfm.aestronglyMeasurable ?_
  · have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) := integrable_const _
    have := h1.mul_prod (zeroDom_integrableOn hy hB ha0 hc0)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa using this
  · refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioi)).2 (Filter.Eventually.of_forall ?_)
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only at hu hv
    have hv0 : 0 < v := hv
    have hτ : UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ) = ⟨⟨u, v⟩, hv0⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos hv0
    set τ : ℍ := UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ)
    have him : τ.im = v := by rw [hτ]; rfl
    have hG := hB0 r τ
    rw [him] at hG
    have hsq : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
    set g := ‖shintaniVecU (q := q) false F r τ‖
    have hg : g ≤ 1 + B / Real.sqrt v := by
      have h2 : g ^ 2 ≤ B / Real.sqrt v := by
        rw [le_div_iff₀ hsq]; exact hG.trans (le_max_left _ _)
      nlinarith [norm_nonneg (shintaniVecU (q := q) false F r τ), sq_nonneg (g - 1)]
    have he : ‖TernaryThetaCosetTranslation.e ((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))‖ = 1 := by
      exact Complex.norm_exp_ofReal_mul_I _
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2)‖ = Real.exp (-a * v) := by
      rw [Complex.norm_exp]
      congr 1
      have h2 : 2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2 =
          ((2 * Real.pi / (n : ℝ) ^ 2 : ℝ) : ℂ) * (Complex.I * (⟨u, v⟩ : ℂ)) := by
        push_cast; ring
      rw [h2, Complex.re_ofReal_mul, ha]
      simp
    simp only [hf, zeroModeTerm]
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, hexp, he]
    simp only [norm_star, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, abs_of_pos hv0,
      abs_of_pos hsq, abs_of_pos hy, Real.abs_exp, one_mul, mul_one]
    unfold zeroDom
    have hcc : -Real.pi * (n : ℝ) ^ 2 * y ^ 2 / (4 * v) = -c / v := by rw [hc]; field_simp
    rw [hcc]
    have : Real.sqrt v * y * g * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2 ≤
        y * (Real.sqrt v + B) * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2 := by
      have : Real.sqrt v * g ≤ Real.sqrt v + B := by
        calc Real.sqrt v * g ≤ Real.sqrt v * (1 + B / Real.sqrt v) := by gcongr
          _ = Real.sqrt v + B := by field_simp
      have e1 : Real.sqrt v * y * g * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2 =
          y * (Real.sqrt v * g) * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2 := by ring
      rw [e1]
      gcongr
    rw [abs_of_pos (mul_pos hsq hy)]
    exact this

/-! ### Odd parity -/

/-- The invariant `Ψ_odd(τ) = ‖G(τ)‖² / √(Im τ)` of the projected odd lift (weight `-1/2`). -/
def liftPsiOdd (F : ℍ → ℂ) (τ : ℍ) : ℝ :=
  normSq (fun s => shintaniVecU (q := q) true F s τ) / Real.sqrt τ.im

lemma liftPsiOdd_T {F : ℍ → ℂ} (τ : ℍ) :
    liftPsiOdd (q := q) F (ModularGroup.T • τ) = liftPsiOdd (q := q) F τ := by
  have h : ModularGroup.T • τ = TernaryThetaCosetTranslation.translate τ := by
    rw [UpperHalfPlane.modular_T_smul]
    ext; simp [TernaryThetaCosetTranslation.translate, add_comm]
  unfold liftPsiOdd
  rw [h]
  have : (fun s => shintaniVecU (q := q) true F s (TernaryThetaCosetTranslation.translate τ)) =
      TernaryThetaAffineSourceSpace.T (q*q) (fun s => shintaniVecU (q := q) true F s τ) :=
    funext fun s => shintaniVecU_T true F s τ
  rw [this, T_normSq]
  simp

lemma liftPsiOdd_S {F : ℍ → ℂ} (hcont : Continuous F) (hd : TernaryThetaDomainPairing.AllCuspDecay F) (τ : ℍ) :
    liftPsiOdd (q := q) F (ModularGroup.S • τ) = liftPsiOdd (q := q) F τ := by
  have h : ModularGroup.S • τ = TernaryThetaFourierInversion.inverted τ := by
    rw [UpperHalfPlane.modular_S_smul]; rfl
  unfold liftPsiOdd
  rw [h]
  set U : VecIndex q → ℂ := fun s => shintaniVecU (q := q) true F s τ with hU
  have hG : (fun s => shintaniVecU (q := q) true F s (TernaryThetaFourierInversion.inverted τ)) =
      (POS.Equiv.sFactor (q*q) true τ * (normalizer (q*q) : ℂ)) • unitaryS (q*q) U := by
    funext s
    rw [shintaniVecU_S true hcont hd s τ]
    simp only [unitaryS, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    have : (normalizer (q*q) : ℂ) ≠ 0 := by exact_mod_cast (normalizer_pos (q*q)).ne'
    field_simp
    rfl
  have hnorm : ‖POS.Equiv.sFactor (q*q) true τ * (normalizer (q*q) : ℂ)‖ ^ 2 = ‖(τ : ℂ)‖⁻¹ := by
    have := congrArg norm (POS.Equiv.sFactor_odd_sq (q*q) τ)
    simpa [norm_pow] using this
  have hns : normSq ((POS.Equiv.sFactor (q*q) true τ * (normalizer (q*q) : ℂ)) • unitaryS (q*q) U) =
      ‖(τ : ℂ)‖⁻¹ * normSq U := by
    unfold normSq
    have e : ∀ i, ‖((POS.Equiv.sFactor (q*q) true τ * (normalizer (q*q) : ℂ)) • unitaryS (q*q) U) i‖ ^ 2 =
        ‖POS.Equiv.sFactor (q*q) true τ * (normalizer (q*q) : ℂ)‖ ^ 2 * ‖unitaryS (q*q) U i‖ ^ 2 := by
      intro i; rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    simp only [e]
    rw [← Finset.mul_sum, hnorm]
    have := unitaryS_normSq (q*q) U
    unfold normSq at this
    rw [this]
  rw [hG, hns, POS.Equiv.sqrt_im_inverted]
  have hρ : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr τ.ne_zero
  have hs : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 τ.im_pos
  field_simp

/-- `Ψ_odd` is invariant under all of `SL₂(ℤ)`. -/
lemma liftPsiOdd_smul {F : ℍ → ℂ} (hcont : Continuous F) (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    liftPsiOdd (q := q) F (g • τ) = liftPsiOdd (q := q) F τ := by
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
    { carrier := {g | ∀ τ : ℍ, liftPsiOdd (q := q) F (g • τ) = liftPsiOdd (q := q) F τ}
      mul_mem' := by
        intro a b ha hb τ
        simp only [Set.mem_setOf_eq] at *
        rw [mul_smul, ha, hb]
      one_mem' := by intro τ; simp
      inv_mem' := by
        intro a ha τ
        simp only [Set.mem_setOf_eq] at *
        rw [← ha (a⁻¹ • τ), smul_inv_smul] }
  have hT : ModularGroup.T ∈ H := fun τ => liftPsiOdd_T τ
  have hS : ModularGroup.S ∈ H := fun τ => liftPsiOdd_S hcont hd τ
  have : H = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hS
    · exact hT
  have hg : g ∈ H := this ▸ Subgroup.mem_top g
  exact hg τ

/-- **Growth of the projected odd lift on all of `ℍ`:** `‖G_r(τ)‖² ≤ B √(Im τ)`. -/
theorem shintaniVecU_growth_odd {F : ℍ → ℂ} (hF : POS.RegularRep q F) :
    ∃ B : ℝ, ∀ (r : VecIndex q) (τ : ℍ), ‖shintaniVecU (q := q) true F r τ‖ ^ 2 ≤ B * Real.sqrt τ.im := by
  have h0 : ∀ r : VecIndex q, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → ‖shintaniVecU (q := q) true F r τ‖ ≤ C := by
    intro r
    obtain ⟨C, hC, h⟩ := shintaniVecU_rapid true hF r 0
    exact ⟨C, hC, fun τ hτ => by simpa using h τ hτ⟩
  choose C0 hC0 hC0b using h0
  have hfd : ∀ τ : ℍ, 1/2 ≤ τ.im → liftPsiOdd (q := q) F τ ≤ ∑ r, 2 * C0 r ^ 2 := by
    intro τ hτ
    unfold liftPsiOdd normSq
    have hv := τ.im_pos
    have hs : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 hv
    have hs2 : 1 / 2 ≤ Real.sqrt τ.im ^ 2 := by rw [Real.sq_sqrt hv.le]; exact hτ
    have hs1 : (1 : ℝ) / 2 ≤ Real.sqrt τ.im := by
      by_contra hlt
      push Not at hlt
      nlinarith
    rw [div_le_iff₀ hs]
    calc _ ≤ ∑ r, C0 r ^ 2 := Finset.sum_le_sum fun r _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hC0b r τ hτ) 2
      _ ≤ (∑ r, 2 * C0 r ^ 2) * Real.sqrt τ.im := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun r _ => by nlinarith [sq_nonneg (C0 r)]
  refine ⟨∑ r, 2 * C0 r ^ 2, fun r τ => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have him : 1/2 ≤ (g • τ).im := by
    have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
    nlinarith [(g • τ).im_pos]
  have hΨ := hfd _ him
  rw [liftPsiOdd_smul hF.continuous hF.decay g τ] at hΨ
  have hs : 0 < Real.sqrt τ.im := Real.sqrt_pos.2 τ.im_pos
  unfold liftPsiOdd normSq at hΨ
  rw [div_le_iff₀ hs] at hΨ
  refine le_trans ?_ hΨ
  exact Finset.single_le_sum (f := fun s => ‖shintaniVecU (q := q) true F s τ‖ ^ 2)
    (fun s _ => sq_nonneg _) (Finset.mem_univ r)

/-- Dominating function for the odd zero-mode summand (`1/v²` density included). -/
def zeroDomOdd (K B a c v : ℝ) : ℝ :=
  K * (1 / Real.sqrt v + B) * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2

lemma zeroDomOdd_integrableOn {K B a c : ℝ} (hK : 0 < K) (hB : 0 ≤ B) (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (zeroDomOdd K B a c) (Ioi (0 : ℝ)) := by
  have hmeas : Measurable (zeroDomOdd K B a c) := by unfold zeroDomOdd; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := K * (1 + B) * (6 / c ^ 3)) (by simp)
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun v hv => ?_)
    obtain ⟨hv0, hv1⟩ := hv
    have hs0 : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
    have hs : Real.sqrt v ≤ 1 := by rw [Real.sqrt_le_one]; exact hv1
    have he1 : Real.exp (-a * v) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    have hq := Real.pow_div_factorial_le_exp (x := c / v) (by positivity) 3
    have he2 : Real.exp (-c / v) ≤ 6 * v ^ 3 / c ^ 3 := by
      have : Real.exp (-c / v) = (Real.exp (c / v))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      rw [this]
      have hpos : 0 < c / v := by positivity
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      calc (6 * v ^ 3 / c ^ 3)⁻¹ = (c / v) ^ 3 / 6 := by field_simp
        _ ≤ _ := by simpa [Nat.factorial] using hq
    have hsv : v ≤ Real.sqrt v := by
      calc v = Real.sqrt v * Real.sqrt v := by rw [Real.mul_self_sqrt hv0.le]
        _ ≤ Real.sqrt v * 1 := by gcongr
        _ = _ := mul_one _
    -- v * (1/√v + B) ≤ 1 + B
    have hk : v * (1 / Real.sqrt v + B) ≤ 1 + B := by
      have : v * (1 / Real.sqrt v) ≤ 1 := by
        rw [mul_one_div, div_le_one hs0]; exact hsv
      nlinarith
    unfold zeroDomOdd
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : K * (1 / Real.sqrt v + B) * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2 ≤
        K * (v * (1 / Real.sqrt v + B)) * 1 * (6 / c ^ 3) := by
      have e : K * (v * (1 / Real.sqrt v + B)) * 1 * (6 / c ^ 3) =
          K * (1 / Real.sqrt v + B) * 1 * (6 * v ^ 3 / c ^ 3) / v ^ 2 := by
        field_simp
      rw [e]
      gcongr
    have h6 : 0 ≤ 6 / c ^ 3 := by positivity
    calc _ ≤ _ := h2
      _ = (K * (v * (1 / Real.sqrt v + B))) * (6 / c ^ 3) := by ring
      _ ≤ (K * (1 + B)) * (6 / c ^ 3) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hK.le) h6
  · have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := a) (by norm_num)
      (by norm_num) ha
    simp only [Real.rpow_one] at hint
    refine Integrable.mono' ((hint.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (K * (1 + B)))
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun v hv => ?_)
    have hv1 : 1 < v := hv
    have hv0 : 0 < v := by linarith
    have hs0 : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
    have hs : 1 ≤ Real.sqrt v := by rw [Real.one_le_sqrt]; exact hv1.le
    have he2 : Real.exp (-c / v) ≤ 1 := by rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hv0.le
    have hv2 : 1 ≤ v ^ 2 := by nlinarith
    have h1s : 1 / Real.sqrt v ≤ 1 := by rw [div_le_one hs0]; exact hs
    unfold zeroDomOdd
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (1 / Real.sqrt v + B) ≤ (1 + B) * v := by nlinarith
    calc K * (1 / Real.sqrt v + B) * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2
        ≤ K * ((1 + B) * v) * Real.exp (-a * v) * 1 / 1 := by
          gcongr
      _ = K * (1 + B) * (v * Real.exp (-a * v)) := by ring

/-- **Strip integrability of the odd zero-mode summands** (O1a-iv core, for a regular representative). -/
theorem zeroModeTermOdd_integrableOn_of_regular {F : ℍ → ℂ} (hF : POS.RegularRep q F) (y : ℝ) (hy : 0 < y) :
    ∀ n ∈ (4 * (q * q)).divisors, ∀ j : ZMod (period (q * q)),
      IntegrableOn (fun p : ℝ × ℝ => zeroModeTermOdd (q * q) (shintaniVecU true F) y n j p.1 p.2 / (p.2 : ℂ) ^ 2)
        (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
  intro n hn j
  have hn' := Nat.mem_divisors.1 hn
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; simp at hn'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨B0, hB0⟩ := shintaniVecU_growth_odd hF
  set B := max B0 0 with hBdef
  have hB : 0 ≤ B := le_max_right _ _
  set a : ℝ := 2 * Real.pi / (n : ℝ) ^ 2 with ha
  set c : ℝ := Real.pi * (n : ℝ) ^ 2 * y ^ 2 / 4 with hc
  set K : ℝ := n * y ^ 2 with hK
  have ha0 : 0 < a := by positivity
  have hc0 : 0 < c := by positivity
  have hK0 : 0 < K := by positivity
  set r := firstFamily (q * q) n j
  set f : ℝ × ℝ → ℂ := fun p => zeroModeTermOdd (q * q) (shintaniVecU true F) y n j p.1 p.2 / (p.2 : ℂ) ^ 2 with hf
  have hGc : Continuous (shintaniVecU (q := q) true F r) := shintaniVecU_continuous true hF r
  have hmk : Measurable (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := Complex.measurableEquivRealProd.symm.measurable
  have hGm : Measurable (fun p : ℝ × ℝ => shintaniVecU (q := q) true F r (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ))) :=
    hGc.measurable.comp (CuspCoordinateMeasure.measurable_ofComplex.comp hmk)
  have hfm : Measurable f := by
    simp only [hf, zeroModeTermOdd]
    have hst := continuous_star.measurable.comp hGm
    have : Measurable (fun p : ℝ × ℝ => Complex.exp (2 * Real.pi * Complex.I * (⟨p.1, p.2⟩ : ℂ) / (n : ℂ) ^ 2)) := by
      fun_prop
    fun_prop
  refine Integrable.mono' (g := fun p : ℝ × ℝ => zeroDomOdd K B a c p.2) ?_ hfm.aestronglyMeasurable ?_
  · have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) := integrable_const _
    have := h1.mul_prod (zeroDomOdd_integrableOn hK0 hB ha0 hc0)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa using this
  · refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioi)).2 (Filter.Eventually.of_forall ?_)
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only at hu hv
    have hv0 : 0 < v := hv
    have hτ : UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ) = ⟨⟨u, v⟩, hv0⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos hv0
    set τ : ℍ := UpperHalfPlane.ofComplex (⟨u, v⟩ : ℂ)
    have him : τ.im = v := by rw [hτ]; rfl
    have hG := hB0 r τ
    rw [him] at hG
    have hsq : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
    set g := ‖shintaniVecU (q := q) true F r τ‖
    have hg0 : 0 ≤ g := norm_nonneg _
    have hg : g ≤ 1 + B * Real.sqrt v := by
      have h2 : g ^ 2 ≤ B * Real.sqrt v := hG.trans (by gcongr; exact le_max_left _ _)
      nlinarith [sq_nonneg (g - 1)]
    have he : ‖TernaryThetaCosetTranslation.e ((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))‖ = 1 := by
      exact Complex.norm_exp_ofReal_mul_I _
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2)‖ = Real.exp (-a * v) := by
      rw [Complex.norm_exp]
      congr 1
      have h2 : 2 * Real.pi * Complex.I * (⟨u, v⟩ : ℂ) / (n : ℂ) ^ 2 =
          ((2 * Real.pi / (n : ℝ) ^ 2 : ℝ) : ℂ) * (Complex.I * (⟨u, v⟩ : ℂ)) := by
        push_cast; ring
      rw [h2, Complex.re_ofReal_mul, ha]
      simp
    simp only [hf, zeroModeTermOdd]
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hexp, he]
    simp only [norm_star, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, abs_of_pos hv0,
      norm_neg, Complex.norm_I, abs_of_pos hsq, abs_of_pos hy, Real.abs_exp, one_mul, mul_one]
    unfold zeroDomOdd
    have hcc : -Real.pi * (n : ℝ) ^ 2 * y ^ 2 / (4 * v) = -c / v := by rw [hc]; field_simp
    rw [hcc]
    have hnn : |(n : ℝ) * y ^ 2 / Real.sqrt v| = K / Real.sqrt v := by
      rw [abs_of_pos (by positivity)]
    rw [hnn]
    have : K / Real.sqrt v * g * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2 ≤
        K * (1 / Real.sqrt v + B) * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2 := by
      have h3 : g / Real.sqrt v ≤ 1 / Real.sqrt v + B := by
        rw [div_le_iff₀ hsq]
        calc g ≤ 1 + B * Real.sqrt v := hg
          _ = (1 / Real.sqrt v + B) * Real.sqrt v := by field_simp
      have e1 : K / Real.sqrt v * g * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2 =
          K * (g / Real.sqrt v) * Real.exp (-a * v) * Real.exp (-c / v) / v ^ 2 := by ring
      rw [e1]
      gcongr
    exact this

end DirichletWeylBound.POS.Unit
