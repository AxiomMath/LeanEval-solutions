module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveHeightExhaustion
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspChartMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspFourierTail
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open CuspFourierMode CuspBandMeasure CuspBandRestriction CuspScaling
open CuspCoordinateMeasure CuspEndDisjointness CuspChartDomain HyperbolicQuotient
open scoped ENNReal Pointwise
variable {q : ℕ} [NeZero q]
local instance horizontal_probability : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := ⟨by simp⟩

/-- Genuine L² cusp restrictions give square-integrable Fourier slices at almost every positive height. -/
theorem slices (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      IntegrableOn (fun x => weightedPull χ f σ n (x,y)) (Set.Ico (0:ℝ) 1) ∧
      IntegrableOn (fun x => ‖weightedPull χ f σ n (x,y)‖^2) (Set.Ico (0:ℝ) 1) := by
  apply (PositiveHeightExhaustion.ae_iff _).mpr
  intro k
  have h := memLp_weightedPull χ f σ n
    (PositiveHeightExhaustion.lower_pos k) (PositiveHeightExhaustion.lower_le_upper k)
  have hi := h.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hi2 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  filter_upwards [hi.prod_left_ae, hi2.prod_left_ae] with y hy hy2
  exact ⟨hy,hy2⟩

/-- Jensen's inequality for the literal negative-phase coefficient, with actual slice integrability. -/
theorem mode_sq_le_ae (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      ENNReal.ofReal (‖mode χ f σ n y‖^2) ≤
        ∫⁻ x in Set.Ico (0:ℝ) 1, ENNReal.ofReal (‖pull (q := q) (representative χ f) σ (x,y)‖^2) := by
  filter_upwards [slices χ f σ n] with y hy
  have h := ProductMeanL2.mean_sq_le (volume.restrict (Set.Ico (0:ℝ) 1)) hy.1 hy.2
  have he : (∫⁻ x in Set.Ico (0:ℝ) 1, ENNReal.ofReal (‖weightedPull χ f σ n (x,y)‖^2)) =
      ∫⁻ x in Set.Ico (0:ℝ) 1, ENNReal.ofReal (‖pull (q := q) (representative χ f) σ (x,y)‖^2) :=
    lintegral_congr (fun x => by rw [norm_weightedPull])
  exact (ENNReal.ofReal_le_ofReal h).trans_eq
    ((ofReal_integral_eq_lintegral_ofReal hy.2 (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).trans he)

/-- Exact weighted mode-tail bound by the mass of the actual scaled cusp strip. -/
theorem tail_le_strip (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) {Y : ℝ} (hY : 0 ≤ Y) :
    (∫⁻ y in Set.Ioi Y, ENNReal.ofReal (‖mode χ f σ n y‖^2 / y^2)) ≤
      ∫⁻ z in scaling q σ • strip Y, ENNReal.ofReal (‖representative χ f z‖^2) := by
  change _ ≤ ∫⁻ z in (fun z : ℍ => scaling q σ • z) '' strip Y, _
  rw [← (CuspStripMeasure.scaling_measurePreserving (q := q) σ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul (scaling q σ))]
  have hm : Measurable (fun z : ℍ => ENNReal.ofReal (‖representative χ f (scaling q σ • z)‖^2)) :=
    (((measurable_representative χ f).comp (measurable_const_smul _)).norm.pow_const 2).ennreal_ofReal
  rw [strip_lintegral _ hm hY]
  apply lintegral_mono_ae
  have h := (mode_sq_le_ae χ f σ n).filter_mono
    (ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi hY) le_rfl))
  filter_upwards [h] with y hy
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he : ENNReal.ofReal (‖mode χ f σ n y‖^2 / y^2) =
      ENNReal.ofReal (1/y^2) * ENNReal.ofReal (‖mode χ f σ n y‖^2) := by
    rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/y^2)]
    congr 1
    ring
  rw [he]
  exact mul_le_mul' le_rfl hy

/-- A genuine atlas cusp strip has at most the squared norm of the original quotient vector. -/
theorem strip_le_norm (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (i : RationalCuspAtlas.Orbits q) {Y : ℝ} (hY : 1 ≤ Y) :
    (∫⁻ z in scaling q (RationalCuspAtlas.matrix i) • strip Y,
      ENNReal.ofReal (‖representative χ f z‖^2)) ≤ ENNReal.ofReal (‖f‖^2) := by
  have hinv : ∀ g : effectiveGamma0 q, ∀ z : ℍ,
      ENNReal.ofReal (‖representative χ f (g • z)‖^2) =
        ENNReal.ofReal (‖representative χ f z‖^2) := by
    intro g z
    rw [representative_automorphic, norm_mul, EffectiveNebentypus.norm_character, one_mul]
  calc
    _ ≤ ∫⁻ z in charts q Y, ENNReal.ofReal (‖representative χ f z‖^2) :=
      lintegral_mono_set (Set.subset_iUnion (fun i => scaling q (RationalCuspAtlas.matrix i) • strip Y) i)
    _ = ∫⁻ z in gamma0Domain q ∩ CuspCompactCore.ends (q := q) Y,
        ENNReal.ofReal (‖representative χ f z‖^2) := (tail_lintegral_eq hY _ hinv).symm
    _ ≤ ∫⁻ z in gamma0Domain q, ENNReal.ofReal (‖representative χ f z‖^2) :=
      lintegral_mono_set Set.inter_subset_left
    _ = ∫⁻ z in gamma0Domain q, ENNReal.ofReal (‖f z‖^2) :=
      lintegral_congr_ae ((representative_ae_domain χ f).fun_comp (fun z : ℂ => ENNReal.ofReal (‖z‖^2)))
    _ = ENNReal.ofReal (‖f‖^2) := L2MassControl.lintegral_sq_norm f

/-- Every genuine Fourier coefficient of an original L² vector is weighted L² on every high cusp tail. -/
theorem tail_le_norm (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (i : RationalCuspAtlas.Orbits q) (n : ℤ) {Y : ℝ} (hY : 1 ≤ Y) :
    (∫⁻ y in Set.Ioi Y, ENNReal.ofReal (‖mode χ f (RationalCuspAtlas.matrix i) n y‖^2 / y^2)) ≤
      ENNReal.ofReal (‖f‖^2) :=
  (tail_le_strip χ f (RationalCuspAtlas.matrix i) n (zero_le_one.trans hY)).trans
    (strip_le_norm χ f i hY)

end DirichletWeylBound.CuspFourierTail
