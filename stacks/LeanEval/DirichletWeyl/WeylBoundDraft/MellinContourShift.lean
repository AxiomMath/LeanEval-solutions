module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HCoarseGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinDualHolomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformMellinDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalContour

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinContourShift

open Complex Real MeasureTheory Set Filter ProductMellin
open scoped Topology ContDiff

variable {q : ℕ} [NeZero q]

/-- Real and imaginary coordinate updates give exactly the intended complex line. -/
theorem verticalLine_update (s : Fin 4 → ℂ) (j : Fin 4) (x t : ℝ) :
    verticalLine (Function.update (fun i => (s i).re) j x)
      (WithLp.toLp 2 (Function.update (fun i => (s i).im) j t)) =
        Function.update s j ((x : ℂ)+(t : ℂ)*I) := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [verticalLine]
  · simp [verticalLine,Function.update_of_ne hij,Complex.re_add_im]

/-- Actual Mellin transforms have uniform rapid decay on a coordinate strip. -/
theorem exists_mellin_update_decay {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (s : Fin 4 → ℂ) (j : Fin 4) (u v : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.uIcc u v, ∀ t : ℝ,
      ‖mellin f (Function.update s j ((x : ℂ)+(t : ℂ)*I))‖ ≤ C/(1+|t|)^N := by
  classical
  let K := (fun x : ℝ => Function.update (fun i => (s i).re) j x) '' Set.uIcc u v
  have hK : IsCompact K := isCompact_uIcc.image (by fun_prop)
  obtain ⟨C,hC,hbound⟩ := UniformMellinDecay.uniform_coordinate_majorant hf ha hs hK 0 N
  refine ⟨C,hC,?_⟩
  intro x hx t
  have he := hbound (Function.update (fun i => (s i).re) j x) ⟨x,hx,rfl⟩
    (WithLp.toLp 2 (Function.update (fun i => (s i).im) j t)) j
  simpa only [pow_zero,one_mul,verticalSpectrum,verticalLine_update,PiLp.toLp_apply,
    Function.update_self] using he

/-- A literal integrable inverse-square majorant tends to zero at both horizontal ends. -/
theorem inverse_square_majorant (C : ℝ) :
    Integrable (fun t : ℝ => C/(1+|t|)^2) ∧
      Tendsto (fun t : ℝ => C/(1+|t|)^2) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => C/(1+|t|)^2) atBot (𝓝 0) := by
  have hi : Integrable (fun t : ℝ => (1+‖t‖)^(-((2 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  refine ⟨?_,?_,?_⟩
  · simpa only [Real.norm_eq_abs,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,div_eq_mul_inv] using hi.const_mul C
  · have h := tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_abs_atTop_atTop)
    simpa only [Function.comp_def,div_eq_mul_inv,inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero] using (h.pow 2).const_mul C
  · have h := tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_abs_atBot_atTop)
    simpa only [Function.comp_def,div_eq_mul_inv,inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero] using (h.pow 2).const_mul C

/-- All horizontal-boundary and vertical-integrability conditions are discharged for the
actual Mellin times signed nonprincipal H expression, with fixed-conductor constants. -/
theorem exists_nonprincipal_update_majorant (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {r : ℝ} (hr : 1/2 < r) (s : Fin 4 → ℂ) (hs : ∀ i, r ≤ (s i).re)
    (j : Fin 4) (u v : ℝ) (hu : r ≤ u) (hv : r ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : (ZMod q)ˣ) (x : ℝ), x ∈ Set.uIcc u v → ∀ t : ℝ,
      ‖mellin f (Function.update s j ((x : ℂ)+(t : ℂ)*I))*
        SignedHDual.nonprincipal χ w (Function.update s j ((x : ℂ)+(t : ℂ)*I))‖ ≤
          C/(1+|t|)^2 := by
  obtain ⟨C,hC,hM⟩ := exists_mellin_update_decay hf ha hsupp s j u v 6
  obtain ⟨D,hD,hH⟩ := HCoarseGrowth.exists_update_bound hq χ hχ hr s hs j (b := max u v)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro w x hx t
  have hx' : x ∈ Set.Icc r (max u v) := ⟨(le_min hu hv).trans hx.1,hx.2⟩
  have he : ‖SignedHDual.nonprincipal χ w (Function.update s j ((x : ℂ)+(t : ℂ)*I))‖ ≤ D*(1+|t|)^4 := by
    simpa only [mul_comm I (t : ℂ)] using hH w x t hx'
  rw [norm_mul]
  calc
    _ ≤ (C/(1+|t|)^6)*(D*(1+|t|)^4) :=
      mul_le_mul (hM x hx t) he (norm_nonneg _) (by positivity)
    _ = (C*D)/(1+|t|)^2 := by
      have ht : (1+|t|) ≠ 0 := by positivity
      field_simp

/-- Genuine infinite nonprincipal coordinate contour shift on the full open product
half-plane. No growth or vanishing-horizontal-edge assumption remains. -/
theorem nonprincipal_vertical_integral_eq (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {r : ℝ} (hr : 1/2 < r) (s : Fin 4 → ℂ) (hs : ∀ i, r ≤ (s i).re)
    (j : Fin 4) (u v : ℝ) (hu : r ≤ u) (hv : r ≤ v) :
    (∫ t : ℝ, mellin f (Function.update s j ((u : ℂ)+(t : ℂ)*I))*
      SignedHDual.nonprincipal χ w (Function.update s j ((u : ℂ)+(t : ℂ)*I))) =
    (∫ t : ℝ, mellin f (Function.update s j ((v : ℂ)+(t : ℂ)*I))*
      SignedHDual.nonprincipal χ w (Function.update s j ((v : ℂ)+(t : ℂ)*I))) := by
  let F : ℂ → ℂ := fun z => mellin f (Function.update s j z)*
    SignedHDual.nonprincipal χ w (Function.update s j z)
  have hF : DifferentiableOn ℂ F {z | z.re ∈ Set.uIcc u v} := by
    intro z hz
    apply (MellinDualHolomorphy.differentiableAt_nonprincipal_product hq χ hχ w
      hf.continuous ha hsupp s j z ?_).differentiableWithinAt
    intro i
    by_cases hij : i = j
    · subst i
      simp only [Function.update_self]
      exact hr.trans_le ((le_min hu hv).trans hz.1)
    · simpa [Function.update_of_ne hij] using hr.trans_le (hs i)
  obtain ⟨C,hC,hbound⟩ := exists_nonprincipal_update_majorant hq χ hχ hf ha hsupp hr s hs j u v hu hv
  obtain ⟨hi,htop,hbot⟩ := inverse_square_majorant C
  exact VerticalContour.vertical_integral_eq_of_majorant F u v hF _ hi (hbound w) htop hbot

/-- Each actual nonprincipal Mellin coordinate integral is a genuine Bochner integral. -/
theorem integrable_nonprincipal_update (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {r : ℝ} (hr : 1/2 < r) (s : Fin 4 → ℂ) (hs : ∀ i, r ≤ (s i).re)
    (j : Fin 4) (u : ℝ) (hu : r ≤ u) :
    Integrable (fun t : ℝ => mellin f (Function.update s j ((u : ℂ)+(t : ℂ)*I))*
      SignedHDual.nonprincipal χ w (Function.update s j ((u : ℂ)+(t : ℂ)*I))) := by
  obtain ⟨C,hC,hbound⟩ := exists_nonprincipal_update_majorant hq χ hχ hf ha hsupp hr s hs j u u hu hu
  have hcont : Continuous (fun t : ℝ => mellin f (Function.update s j ((u : ℂ)+(t : ℂ)*I))*
      SignedHDual.nonprincipal χ w (Function.update s j ((u : ℂ)+(t : ℂ)*I))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hreal : ∀ i, 1/2 < (Function.update s j ((u : ℂ)+(t : ℂ)*I) i).re := by
      intro i
      by_cases hij : i = j
      · subst i
        simpa using hr.trans_le hu
      · simpa [Function.update_of_ne hij] using hr.trans_le (hs i)
    have hp : ContinuousAt (fun t : ℝ => (u : ℂ)+(t : ℂ)*I) t := by fun_prop
    exact (MellinDualHolomorphy.differentiableAt_nonprincipal_product hq χ hχ w
      hf.continuous ha hsupp s j _ hreal).continuousAt.comp (f := fun t : ℝ => (u : ℂ)+(t : ℂ)*I) hp
  exact (inverse_square_majorant C).1.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (hbound w u Set.left_mem_uIcc))

end DirichletWeylBound.MellinContourShift
