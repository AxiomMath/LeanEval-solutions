module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoordinateIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.HCoarseGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformMellinDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinContourShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ProductMellinShift
open Complex Real MeasureTheory Set ProductMellin
open scoped Topology ContDiff

variable {q : ℕ} [NeZero q]

/-- The actual nonprincipal Mellin integrand, in the Euclidean imaginary coordinates. -/
def integrand (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (f : Space 4 → ℂ) (σ : Fin 4 → ℝ) (t : Space 4) : ℂ :=
  verticalSpectrum f σ t * SignedHDual.nonprincipal χ w (verticalLine σ t)

theorem continuous_verticalLine (σ : Fin 4 → ℝ) : Continuous (verticalLine σ) := by
  exact continuous_pi (fun i => continuous_const.add
    ((Complex.continuous_ofReal.comp (contDiff_coordinate i).continuous).mul continuous_const))

/-- The complex sup norm is bounded by the actual Euclidean imaginary norm. -/
theorem norm_verticalLine_le (σ : Fin 4 → ℝ) (t : Space 4) :
    ‖verticalLine σ t‖ ≤ (1+‖σ‖)*(1+‖t‖) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    ‖verticalLine σ t i‖ ≤ |σ i|+|t i| := by
      simpa [verticalLine] using norm_add_le ((σ i):ℂ) ((t i:ℂ)*I)
    _ ≤ ‖σ‖+‖t‖ := add_le_add
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm σ i)
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t i)
    _ ≤ _ := by nlinarith [norm_nonneg σ,norm_nonneg t]

theorem continuous_nonprincipal_line (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) :
    Continuous (fun t : Space 4 => SignedHDual.nonprincipal χ w (verticalLine σ t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (SignedHDual.differentiableAt_nonprincipal hq χ hχ w _
    (by simpa [verticalLine] using hσ)).continuousAt.comp (continuous_verticalLine σ).continuousAt

/-- Genuine full four-dimensional integrability from fixed-conductor H growth and actual rapid Mellin decay. -/
theorem integrable_integrand_of_lower (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {r : ℝ} (hr : 1/2 < r) (σ : Fin 4 → ℝ) (hσ : ∀ i, r ≤ σ i) :
    Integrable (integrand χ w f σ) := by
  obtain ⟨C,hC,hbound⟩ := HCoarseGrowth.exists_nonprincipal_bound hq χ hχ hr
  obtain ⟨B,hB,hi⟩ := UniformMellinDecay.uniform_weighted_integral hf ha hs
    (isCompact_singleton (x := σ)) 4
  have hm := (integrable_verticalSpectrum hf ha hs σ).aestronglyMeasurable.mul
    (continuous_nonprincipal_line hq χ hχ w σ (fun i => hr.trans_le (hσ i))).aestronglyMeasurable
  apply ((hi σ (mem_singleton σ)).1.const_mul (C*(1+‖σ‖)^4)).mono' hm
  apply Filter.Eventually.of_forall
  intro t
  have hH : ‖SignedHDual.nonprincipal χ w (verticalLine σ t)‖ ≤
      C*(1+‖σ‖)^4*(1+‖t‖)^4 := by
    calc
      _ ≤ C*‖verticalLine σ t‖^4 := hbound w _ (by simpa [verticalLine] using hσ)
      _ ≤ C*((1+‖σ‖)*(1+‖t‖))^4 := by gcongr; exact norm_verticalLine_le σ t
      _ = _ := by ring
  calc
    ‖integrand χ w f σ t‖ = ‖verticalSpectrum f σ t‖ * ‖SignedHDual.nonprincipal χ w (verticalLine σ t)‖ := norm_mul _ _
    _ ≤ ‖verticalSpectrum f σ t‖ * (C*(1+‖σ‖)^4*(1+‖t‖)^4) := mul_le_mul_of_nonneg_left hH (norm_nonneg _)
    _ = (C*(1+‖σ‖)^4)*((1+‖t‖)^4*‖verticalSpectrum f σ t‖) := by ring

/-- Two real vectors in the open half-plane admit one common strict lower boundary. -/
theorem exists_common_lower (σ τ : Fin 4 → ℝ)
    (hσ : ∀ i, 1/2 < σ i) (hτ : ∀ i, 1/2 < τ i) :
    ∃ r : ℝ, 1/2 < r ∧ (∀ i, r ≤ σ i) ∧ (∀ i, r ≤ τ i) := by
  obtain ⟨j,hj⟩ := Finite.exists_min (fun i => min (σ i) (τ i))
  exact ⟨min (σ j) (τ j),lt_min (hσ j) (hτ j),
    fun i => (hj i).trans (min_le_left _ _),fun i => (hj i).trans (min_le_right _ _)⟩

theorem integrable_integrand (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) : Integrable (integrand χ w f σ) := by
  obtain ⟨r,hr,hσr,_⟩ := exists_common_lower σ σ hσ hσ
  exact integrable_integrand_of_lower hq χ hχ w hf ha hs hr σ hσr

/-- Literal compatibility of the real-coordinate split with complex contour updates. -/
theorem verticalLine_insert_update (σ : Fin 4 → ℝ) (j : Fin 4)
    (u x : ℝ) (y : Fin 3 → ℝ) :
    verticalLine (Function.update σ j u) (CoordinateIntegral.insert j x y) =
      Function.update (verticalLine σ (CoordinateIntegral.insert j 0 y)) j
        ((u : ℂ)+(x : ℂ)*I) := by
  apply funext
  rw [j.forall_iff_succAbove]
  constructor
  · simp [verticalLine,CoordinateIntegral.insert]
  · intro i
    simp [verticalLine,CoordinateIntegral.insert,Fin.succAbove_ne]

/-- Full Euclidean integral invariance under one coordinate shift, with genuine Fubini integrability. -/
theorem integral_update_of_lower (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {r : ℝ} (hr : 1/2 < r) (σ : Fin 4 → ℝ) (hσ : ∀ i, r ≤ σ i)
    (j : Fin 4) (u : ℝ) (hu : r ≤ u) :
    (∫ t, integrand χ w f σ t) = ∫ t, integrand χ w f (Function.update σ j u) t := by
  have hσ' : ∀ i, r ≤ Function.update σ j u i := by
    intro i
    by_cases hij : i=j
    · subst i; simpa using hu
    · simpa [Function.update_of_ne hij] using hσ i
  rw [CoordinateIntegral.integral_eq_insert (integrable_integrand_of_lower hq χ hχ w hf ha hs hr σ hσ) j,
    CoordinateIntegral.integral_eq_insert (integrable_integrand_of_lower hq χ hχ w hf ha hs hr _ hσ') j]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have he := MellinContourShift.nonprincipal_vertical_integral_eq hq χ hχ w hf ha hs hr
    (verticalLine σ (CoordinateIntegral.insert j 0 y)) (by simpa [verticalLine] using hσ)
    j (σ j) u (hσ j) hu
  have hl (x : ℝ) : verticalLine σ (CoordinateIntegral.insert j x y) =
      Function.update (verticalLine σ (CoordinateIntegral.insert j 0 y)) j
        (((σ j) : ℂ)+(x : ℂ)*I) := by
    simpa using verticalLine_insert_update σ j (σ j) x y
  dsimp only
  unfold integrand verticalSpectrum
  conv_lhs =>
    arg 2
    ext x
    rw [hl x]
  conv_rhs =>
    arg 2
    ext x
    rw [verticalLine_insert_update]
  exact he

/-- Successive coordinate shifts give genuine full product-half-plane invariance. -/
theorem integral_eq_of_lower (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {r : ℝ} (hr : 1/2 < r) (σ τ : Fin 4 → ℝ)
    (hσ : ∀ i, r ≤ σ i) (hτ : ∀ i, r ≤ τ i) :
    (∫ t, integrand χ w f σ t) = ∫ t, integrand χ w f τ t := by
  classical
  have hS : ∀ S : Finset (Fin 4), (∫ t, integrand χ w f σ t) =
      ∫ t, integrand χ w f (fun i => if i ∈ S then τ i else σ i) t := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      have hb : ∀ i, r ≤ (if i ∈ S then τ i else σ i) := by
        intro i; split_ifs <;> [exact hτ i; exact hσ i]
      have he := integral_update_of_lower hq χ hχ w hf ha hs hr _ hb j (τ j) (hτ j)
      have hu : (fun i => if i ∈ insert j S then τ i else σ i) =
          Function.update (fun i => if i ∈ S then τ i else σ i) j (τ j) := by
        funext i
        by_cases hij : i=j
        · subst i; simp
        · simp [hij]
      rw [hu]
      exact ih.trans he
  simpa using hS Finset.univ

/-- The literal four-dimensional nonprincipal Mellin integral is independent of every real part above one half. -/
theorem nonprincipal_integral_eq (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ τ : Fin 4 → ℝ) (hσ : ∀ i, 1/2 < σ i) (hτ : ∀ i, 1/2 < τ i) :
    (∫ t : Space 4, verticalSpectrum f σ t * SignedHDual.nonprincipal χ w (verticalLine σ t)) =
      ∫ t : Space 4, verticalSpectrum f τ t * SignedHDual.nonprincipal χ w (verticalLine τ t) := by
  obtain ⟨r,hr,hσr,hτr⟩ := exists_common_lower σ τ hσ hτ
  exact integral_eq_of_lower hq χ hχ w hf ha hs hr σ τ hσr hτr

end DirichletWeylBound.ProductMellinShift
