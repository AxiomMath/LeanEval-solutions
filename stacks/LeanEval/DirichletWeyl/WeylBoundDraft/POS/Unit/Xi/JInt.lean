module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTileDecayPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlaneHyperbolicAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure

set_option maxSynthPendingDepth 3

/-!
# Integrability of the geodesic integrand, auxiliary lemmas
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set
open TernaryThetaPrincipalDomain (domain group)

/-- The combined test weight `jWeight b z · e^{−4πv x²/y²}` of the geodesic integral `J`. -/
def Wt (b : Bool) (v : ℝ) (z : ℍ) : ℂ :=
  jWeight b z * ((Real.exp (-4 * Real.pi * v * (z.re / z.im) ^ 2) : ℝ) : ℂ)

variable {q : ℕ} [NeZero q]

/-- A regular test function is globally bounded. -/
theorem regTest_bound {F : ℍ → ℂ} (hreg : POS.IsRegTest q F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖F z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := FiniteTileDecayPairing.domain_bound (q * q) F (fun _ => (1 : ℂ))
    hreg.2.continuous continuous_const hreg.2.decay 0 (fun σ => ⟨1, zero_le_one, by simp⟩)
  have hcont := hreg.2.continuous
  have hae : (fun z => ((min ‖F z‖ M : ℝ) : ℂ)) =ᵐ[volume] (fun z => ((‖F z‖ : ℝ) : ℂ)) := by
    filter_upwards [HyperbolicQuotient.ae_covers_subgroupDomain (group (q * q))] with z hc
    obtain ⟨g, hg⟩ := hc
    have hinv := hreg.1.2.1 ⟨g.val, TernaryThetaPrincipalDomain.group_le (q * q) g.property⟩ z
    have hb : ‖F (g • z)‖ ≤ M := by
      have := hM _ hg
      simpa using this
    have e : F (g • z) = F z := hinv
    rw [e] at hb
    simp [hb]
  have := PlaneHyperbolicAE.eq_of_ae hae (by fun_prop) (by fun_prop)
  refine ⟨M, hM0, fun z => ?_⟩
  have h := congrFun this z
  simp only [Complex.ofReal_inj] at h
  exact h ▸ min_le_right _ _

theorem im_S_smul (z : ℍ) : (ModularGroup.S • z).im = z.im / Complex.normSq (z : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]
  change ((-(z : ℂ))⁻¹).im = _
  rw [Complex.inv_im]
  simp [div_eq_mul_inv]

theorem S_smul_S_smul (z : ℍ) : ModularGroup.S • (ModularGroup.S • z) = z := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_S_smul]
  ext
  simp

theorem decay_helper {g : ℍ → ℂ} {M A b Y : ℝ} (hM : ∀ w, ‖g w‖ ≤ M) (hM0 : 0 ≤ M) (hA : 0 ≤ A)
    (hb : 0 < b) (hd : ∀ w : ℍ, Y ≤ w.im → ‖g w‖ ≤ A * Real.exp (-b * w.im)) (w : ℍ) :
    ‖g w‖ ≤ max A (M * Real.exp (b * Y)) * Real.exp (-b * w.im) := by
  by_cases h : Y ≤ w.im
  · exact (hd w h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push Not at h
    refine (hM w).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right hM0 (Real.one_le_exp ?_)
    nlinarith

/-- Exponential decay of a regular test function at the cusps `∞` and `0`, valid on all of `ℍ`. -/
theorem regTest_decay {F : ℍ → ℂ} (hreg : POS.IsRegTest q F) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ z : ℍ, ‖F z‖ ≤ C * Real.exp (-b * z.im) ∧
      ‖F z‖ ≤ C * Real.exp (-b * (z.im / Complex.normSq (z : ℂ))) := by
  obtain ⟨M, hM0, hM⟩ := regTest_bound hreg
  obtain ⟨A1, hA1, b1, hb1, Y1, hd1⟩ := hreg.2.decay 1
  obtain ⟨A2, hA2, b2, hb2, Y2, hd2⟩ := hreg.2.decay ModularGroup.S
  have h1 := decay_helper (g := F) hM hM0 hA1 hb1 (fun w hw => by simpa using hd1 w hw)
  have h2 := decay_helper (g := fun w => F (ModularGroup.S • w)) (fun w => hM _) hM0 hA2 hb2 hd2
  have hC : 0 ≤ max (max A1 (M * Real.exp (b1 * Y1))) (max A2 (M * Real.exp (b2 * Y2))) :=
    le_max_of_le_left (le_max_of_le_left hA1)
  refine ⟨_, min b1 b2, hC, lt_min hb1 hb2, fun z => ⟨?_, ?_⟩⟩
  · refine (h1 z).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC)
    nlinarith [min_le_left b1 b2, z.im_pos]
  · have hpos : 0 < z.im / Complex.normSq (z : ℂ) := by
      have := z.im_pos
      have : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.2 z.ne_zero
      positivity
    have := h2 (ModularGroup.S • z)
    rw [S_smul_S_smul, im_S_smul] at this
    refine this.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC)
    nlinarith [min_le_right b1 b2]

/-- Tonelli for the hyperbolic volume on all of `ℍ`, in coordinates `(x, y)`. -/
theorem lintegral_hyp (f : ℍ → ENNReal) (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ,
      ENNReal.ofReal (1 / y ^ 2) * f (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) := by
  have h1 := CuspCoordinateMeasure.hyperbolic_lintegral f hf Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ] at h1
  rw [h1]
  have himg : UpperHalfPlane.coe '' (Set.univ : Set ℍ) =
      Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    ext z
    constructor
    · rintro ⟨w, -, rfl⟩
      exact ⟨trivial, w.im_pos⟩
    · rintro ⟨-, hy⟩
      exact ⟨⟨z, hy⟩, trivial, rfl⟩
  rw [himg]
  have he := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun w : ℂ => ENNReal.ofReal (1 / w.im ^ 2) * f (UpperHalfPlane.ofComplex w))
    (Set.univ ×ˢ Set.Ioi (0 : ℝ))
  rw [MeasurableEquiv.image_symm] at he
  rw [← he]
  change (∫⁻ p : ℝ × ℝ in Set.univ ×ˢ Set.Ioi 0,
    ENNReal.ofReal (1 / p.2 ^ 2) * f (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ))) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod_symm]
  · simp only [Measure.restrict_univ]
  · apply Measurable.aemeasurable
    exact (measurable_const.div (measurable_snd.pow_const 2)).ennreal_ofReal.mul
      (hf.comp (CuspCoordinateMeasure.measurable_ofComplex.comp (Complex.measurableEquivRealProd.symm.measurable)))

theorem expTail_lt_top {b : ℝ} (hb : 0 < b) :
    (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * y))) < ⊤ := by
  have := integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0
  exact this.lintegral_lt_top

/-- The `y`-integral (against `dy / y`) of `exp (-b max(y, 1/(y (1+t²))))`. -/
theorem y_lintegral_le {b : ℝ} (hb : 0 < b) (t : ℝ) :
    (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / y) *
        ENNReal.ofReal (Real.exp (-b * max y (1 / (y * (1 + t ^ 2)))))) ≤
      (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * y))) +
        ENNReal.ofReal ((1 + t ^ 2) / b) := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hpt : ∀ y ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / y) *
        ENNReal.ofReal (Real.exp (-b * max y (1 / (y * (1 + t ^ 2))))) ≤
      ENNReal.ofReal (Real.exp (-b * y)) +
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ((1 + t ^ 2) / b)) y := by
    intro y hy
    have hy0 : 0 < y := hy
    rw [← ENNReal.ofReal_mul (by positivity)]
    by_cases h1 : 1 ≤ y
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      · have : 1 / y ≤ 1 := by rw [div_le_one hy0]; exact h1
        calc 1 / y * Real.exp (-b * max y (1 / (y * (1 + t ^ 2)))) ≤ 1 * Real.exp (-b * y) := by
              apply mul_le_mul this (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le zero_le_one
              nlinarith [le_max_left y (1 / (y * (1 + t ^ 2)))]
          _ = _ := one_mul _
    · push Not at h1
      refine le_trans ?_ (le_add_of_nonneg_left bot_le)
      rw [Set.indicator_of_mem (show y ∈ Set.Ioc (0 : ℝ) 1 from ⟨hy0, h1.le⟩)]
      apply ENNReal.ofReal_le_ofReal
      have hw : 0 < b * (1 / (y * (1 + t ^ 2))) := by positivity
      have h2 : Real.exp (-b * max y (1 / (y * (1 + t ^ 2)))) ≤ 1 / (b * (1 / (y * (1 + t ^ 2)))) := by
        refine le_trans (Real.exp_le_exp.2 (show -b * max y (1 / (y * (1 + t ^ 2))) ≤ -(b * (1 / (y * (1 + t ^ 2)))) by
          nlinarith [le_max_right y (1 / (y * (1 + t ^ 2)))])) ?_
        rw [Real.exp_neg]
        refine (inv_anti₀ hw ?_).trans_eq (one_div _).symm
        have := Real.add_one_le_exp (b * (1 / (y * (1 + t ^ 2))))
        linarith
      calc 1 / y * Real.exp (-b * max y (1 / (y * (1 + t ^ 2)))) ≤ 1 / y * (1 / (b * (1 / (y * (1 + t ^ 2))))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 + t ^ 2) / b := by field_simp
  calc _ ≤ ∫⁻ y in Set.Ioi (0 : ℝ), (ENNReal.ofReal (Real.exp (-b * y)) +
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ((1 + t ^ 2) / b)) y) :=
          setLIntegral_mono' measurableSet_Ioi hpt
    _ ≤ _ := by
      rw [lintegral_add_left (by fun_prop)]
      refine add_le_add_right ?_ _
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_indicator_const measurableSet_Ioc]
      simp

theorem lintegral_comp_div_real {g : ℝ → ENNReal} (hg : Measurable g) {y : ℝ} (hy : 0 < y) :
    (∫⁻ x : ℝ, g (x / y)) = ENNReal.ofReal y * ∫⁻ t, g t := by
  have h := Real.map_volume_mul_left (a := y⁻¹) (inv_ne_zero hy.ne')
  have h2 := lintegral_map (μ := (volume : Measure ℝ)) hg (measurable_const_mul y⁻¹)
  rw [h] at h2
  simp only [abs_inv, inv_inv, abs_of_pos hy, lintegral_smul_measure, smul_eq_mul] at h2
  rw [h2]
  simp [div_eq_inv_mul]

theorem integrable_polyGauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (1 + t ^ 2) ^ 2 * Real.exp (-c * t ^ 2)) := by
  have h0 := integrable_exp_neg_mul_sq hc
  have h2 := integrable_rpow_mul_exp_neg_mul_sq hc (s := 2) (by norm_num)
  have h4 := integrable_rpow_mul_exp_neg_mul_sq hc (s := 4) (by norm_num)
  simp only [Real.rpow_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2 h4
  have := (h0.add (h2.const_mul 2)).add h4
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply]
  ring

/-- The majorant of the integrand in the coordinates `t = x / y`, `y`. -/
@[irreducible] def Phi (C b v t y : ℝ) : ℝ :=
  C * (1 + 2 * |t|) * Real.exp (-4 * Real.pi * v * t ^ 2) *
    Real.exp (-b * max y (1 / (y * (1 + t ^ 2))))

theorem measurable_Phi (C b v : ℝ) : Measurable (fun p : ℝ × ℝ => Phi C b v p.1 p.2) := by
  unfold Phi
  fun_prop

theorem phi_y_lintegral_le {C b v : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (t : ℝ) :
    (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / y) * ENNReal.ofReal (Phi C b v t y)) ≤
      ENNReal.ofReal (C * (1 + 2 * |t|) * Real.exp (-4 * Real.pi * v * t ^ 2)) *
        ((∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * y))) +
          ENNReal.ofReal ((1 + t ^ 2) / b)) := by
  have hP : 0 ≤ C * (1 + 2 * |t|) * Real.exp (-4 * Real.pi * v * t ^ 2) := by positivity
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal (1 / y) *
      ENNReal.ofReal (Real.exp (-b * max y (1 / (y * (1 + t ^ 2)))))) := by
    fun_prop
  have : ∀ y : ℝ, ENNReal.ofReal (1 / y) * ENNReal.ofReal (Phi C b v t y) =
      ENNReal.ofReal (C * (1 + 2 * |t|) * Real.exp (-4 * Real.pi * v * t ^ 2)) *
        (ENNReal.ofReal (1 / y) *
          ENNReal.ofReal (Real.exp (-b * max y (1 / (y * (1 + t ^ 2)))))) := by
    intro y
    unfold Phi
    rw [ENNReal.ofReal_mul (by positivity)]
    ring
  simp_rw [this]
  rw [lintegral_const_mul _ hm]
  exact mul_le_mul_right (y_lintegral_le hb t) _

theorem final_lt_top {C b v : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hv : 0 < v) {A : ENNReal} (hA : A < ⊤) :
    (∫⁻ t : ℝ, ENNReal.ofReal (C * (1 + 2 * |t|) * Real.exp (-4 * Real.pi * v * t ^ 2)) *
      (A + ENNReal.ofReal ((1 + t ^ 2) / b))) < ⊤ := by
  set a := A.toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hAa : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hA.ne).symm
  have hc : 0 < 4 * Real.pi * v := by positivity
  have hint : Integrable (fun t : ℝ => (2 * C * (a + 1 / b)) *
      ((1 + t ^ 2) ^ 2 * Real.exp (-(4 * Real.pi * v) * t ^ 2))) :=
    (integrable_polyGauss hc).const_mul _
  refine lt_of_le_of_lt (lintegral_mono fun t => ?_) hint.lintegral_lt_top
  rw [hAa, ← ENNReal.ofReal_add ha0 (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 1 + 2 * |t| ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have h2 : a + (1 + t ^ 2) / b ≤ (a + 1 / b) * (1 + t ^ 2) := by
    have : (1 + t ^ 2) / b = 1 / b * (1 + t ^ 2) := by ring
    rw [this]
    nlinarith [sq_nonneg t, mul_nonneg ha0 (sq_nonneg t)]
  have hE : Real.exp (-4 * Real.pi * v * t ^ 2) = Real.exp (-(4 * Real.pi * v) * t ^ 2) := by ring_nf
  rw [hE]
  have hE0 := (Real.exp_pos (-(4 * Real.pi * v) * t ^ 2)).le
  have hq : 0 ≤ a + (1 + t ^ 2) / b := by positivity
  calc C * (1 + 2 * |t|) * Real.exp (-(4 * Real.pi * v) * t ^ 2) * (a + (1 + t ^ 2) / b)
      ≤ C * (2 * (1 + t ^ 2)) * Real.exp (-(4 * Real.pi * v) * t ^ 2) * ((a + 1 / b) * (1 + t ^ 2)) := by
        gcongr
    _ = _ := by ring

theorem inner_x_eq (C b v : ℝ) {y : ℝ} (hy : y ∈ Set.Ioi (0 : ℝ)) : (∫⁻ x : ℝ, ENNReal.ofReal (1 / y ^ 2) *
      ENNReal.ofReal (Phi C b v (x / y) y)) =
        ENNReal.ofReal (1 / y) * ∫⁻ t : ℝ, ENNReal.ofReal (Phi C b v t y) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Phi C b v p.1 p.2)) :=
    (measurable_Phi C b v).ennreal_ofReal
  have hy0 : 0 < y := hy
  have hg : Measurable (fun t : ℝ => ENNReal.ofReal (Phi C b v t y)) :=
    hmeas.comp (measurable_id.prodMk measurable_const)
  have hm2 : Measurable (fun x : ℝ => ENNReal.ofReal (Phi C b v (x / y) y)) :=
    hg.comp (measurable_id.div_const y)
  rw [lintegral_const_mul _ hm2,
    lintegral_comp_div_real hg hy0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

theorem swap_phi (C b v : ℝ) : (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / y) *
      ∫⁻ t : ℝ, ENNReal.ofReal (Phi C b v t y)) =
      ∫⁻ t : ℝ, ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / y) * ENNReal.ofReal (Phi C b v t y) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Phi C b v p.1 p.2)) :=
    (measurable_Phi C b v).ennreal_ofReal
  have hg : ∀ y : ℝ, Measurable (fun t : ℝ => ENNReal.ofReal (Phi C b v t y)) := fun y =>
    hmeas.comp (measurable_id.prodMk measurable_const)
  have hm3 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Phi C b v p.2 p.1)) :=
    hmeas.comp measurable_swap
  have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1)) := by fun_prop
  have hf : AEMeasurable (Function.uncurry fun (y t : ℝ) =>
      ENNReal.ofReal (1 / y) * ENNReal.ofReal (Phi C b v t y))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    (hm1.mul hm3).aemeasurable
  have e1 : ∀ y : ℝ, ENNReal.ofReal (1 / y) * ∫⁻ t : ℝ, ENNReal.ofReal (Phi C b v t y) =
      ∫⁻ t : ℝ, ENNReal.ofReal (1 / y) * ENNReal.ofReal (Phi C b v t y) :=
    fun y => (lintegral_const_mul _ (hg y)).symm
  simp_rw [e1]
  exact lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume)
    (f := fun (y t : ℝ) => ENNReal.ofReal (1 / y) * ENNReal.ofReal (Phi C b v t y)) hf

theorem core_lt_top {C b v : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hv : 0 < v) :
    (∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ,
      ENNReal.ofReal (1 / y ^ 2) * ENNReal.ofReal (Phi C b v (x / y) y)) < ⊤ := by
  have step1 := fun y (hy : y ∈ Set.Ioi (0 : ℝ)) => inner_x_eq C b v hy
  rw [setLIntegral_congr_fun measurableSet_Ioi step1]
  have step2 := swap_phi C b v
  have h3 : (∫⁻ t : ℝ, ∫⁻ y in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (1 / y) * ENNReal.ofReal (Phi C b v t y)) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (C * (1 + 2 * |t|) * Real.exp (-4 * Real.pi * v * t ^ 2)) *
        ((∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-b * y))) +
          ENNReal.ofReal ((1 + t ^ 2) / b)) :=
    lintegral_mono fun t => phi_y_lintegral_le hC hb (v := v) t
  exact lt_of_eq_of_lt step2 (lt_of_le_of_lt h3 (final_lt_top hC hb hv (expTail_lt_top hb)))

theorem norm_Wt_le (b : Bool) (v : ℝ) (z : ℍ) :
    ‖Wt b v z‖ ≤ (1 + 2 * |z.re / z.im|) * Real.exp (-4 * Real.pi * v * (z.re / z.im) ^ 2) := by
  unfold Wt jWeight
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  cases b
  · simp
  · simp only
    rw [Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, abs_mul]
    norm_num

theorem continuous_Wt (b : Bool) (v : ℝ) : Continuous (Wt b v) := by
  have hi : ∀ z : ℍ, z.im ≠ 0 := fun z => z.im_pos.ne'
  unfold Wt jWeight
  cases b
  · simp only
    have : Continuous (fun z : ℍ => Real.exp (-4 * Real.pi * v * (z.re / z.im) ^ 2)) := by
      apply Real.continuous_exp.comp
      exact continuous_const.mul ((UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im hi).pow 2)
    fun_prop
  · simp only
    have : Continuous (fun z : ℍ => Real.exp (-4 * Real.pi * v * (z.re / z.im) ^ 2)) := by
      apply Real.continuous_exp.comp
      exact continuous_const.mul ((UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im hi).pow 2)
    have h2 : Continuous (fun z : ℍ => 2 * z.re / z.im) :=
      (continuous_const.mul UpperHalfPlane.continuous_re).div UpperHalfPlane.continuous_im hi
    fun_prop

theorem norm_integrand_le {F : ℍ → ℂ} {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hF : ∀ z : ℍ, ‖F z‖ ≤ C * Real.exp (-b * z.im) ∧
      ‖F z‖ ≤ C * Real.exp (-b * (z.im / Complex.normSq (z : ℂ))))
    (β : Bool) (v : ℝ) (z : ℍ) :
    ‖star (F z) * Wt β v z‖ ≤ Phi C b v (z.re / z.im) z.im := by
  have hy := z.im_pos
  have hns : Complex.normSq (z : ℂ) = z.im ^ 2 * (1 + (z.re / z.im) ^ 2) := by
    rw [Complex.normSq_apply]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    field_simp
    ring
  have hq : z.im / Complex.normSq (z : ℂ) = 1 / (z.im * (1 + (z.re / z.im) ^ 2)) := by
    rw [hns]; field_simp
  have hFb : ‖F z‖ ≤ C * Real.exp (-b * max z.im (1 / (z.im * (1 + (z.re / z.im) ^ 2)))) := by
    rcases le_total z.im (1 / (z.im * (1 + (z.re / z.im) ^ 2))) with h | h
    · rw [max_eq_right h, ← hq]; exact (hF z).2
    · rw [max_eq_left h]; exact (hF z).1
  rw [norm_mul, norm_star]
  have hW := norm_Wt_le β v z
  rw [Phi]
  calc ‖F z‖ * ‖Wt β v z‖ ≤ (C * Real.exp (-b * max z.im (1 / (z.im * (1 + (z.re / z.im) ^ 2))))) *
        ((1 + 2 * |z.re / z.im|) * Real.exp (-4 * Real.pi * v * (z.re / z.im) ^ 2)) :=
        mul_le_mul hFb hW (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **Integrability of the geodesic integrand** for a regular test function. -/
theorem J_integrable_of_regTest {F : ℍ → ℂ} (hreg : POS.IsRegTest q F) (β : Bool) (v : ℝ) (hv : 0 < v) :
    Integrable (fun z : ℍ => star (F z) * Wt β v z) := by
  obtain ⟨C, b, hC, hb, hF⟩ := regTest_decay hreg
  have hcont : Continuous (fun z : ℍ => star (F z) * Wt β v z) :=
    hreg.2.continuous.star.mul (continuous_Wt β v)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hle : ∀ z : ℍ, ‖star (F z) * Wt β v z‖ₑ ≤
      ENNReal.ofReal (Phi C b v (z.re / z.im) z.im) := fun z => by
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (norm_integrand_le hC hb hF β v z)
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  have hm : Measurable (fun z : ℍ => ENNReal.ofReal (Phi C b v (z.re / z.im) z.im)) :=
    ((measurable_Phi C b v).comp
      ((UpperHalfPlane.continuous_re.measurable.div UpperHalfPlane.continuous_im.measurable).prodMk
        UpperHalfPlane.continuous_im.measurable)).ennreal_ofReal
  rw [lintegral_hyp _ hm]
  refine lt_of_eq_of_lt ?_ (core_lt_top hC hb hv)
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  refine lintegral_congr fun x => ?_
  have hy0 : 0 < y := hy
  have himp : (0 : ℝ) < (⟨x, y⟩ : ℂ).im := hy0
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos himp]

end DirichletWeylBound.POS.Unit.Xi
