module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactOrbitL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactOrbitMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSliceAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.EquivariantDomainL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspBandRestriction
open MeasureTheory CuspBandMeasure CuspScaling CuspidalZeroMode CompactOrbitMass CompactOrbitL2
open CompactQuotientL2 CuspCoordinateMeasure
open scoped ENNReal Pointwise
variable {q : ℕ} [NeZero q]

def pull (F : UpperHalfPlane → ℂ) (σ : KloostermanCosets.SL2) (p : ℝ × ℝ) : ℂ :=
  F (scaling q σ • UpperHalfPlane.ofComplex (⟨p.1,p.2⟩:ℂ))

theorem measurable_pull {F : UpperHalfPlane → ℂ} (hF : Measurable F) (σ : KloostermanCosets.SL2) :
    Measurable (pull (q := q) F σ) :=
  hF.comp ((measurable_const_smul _).comp (measurable_ofComplex.comp
    Complex.measurableEquivRealProd.symm.measurable))

theorem pull_ae {F G : UpperHalfPlane → ℂ} (hF : Measurable F) (hG : Measurable G)
    (h : F =ᵐ[volume] G) (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) :
    pull (q := q) F σ =ᵐ[bandMeasure a b] pull (q := q) G σ := by
  have hm : MeasurableSet {p : ℝ × ℝ | pull (q := q) F σ p = pull (q := q) G σ p} :=
    measurableSet_eq_fun (measurable_pull hF σ) (measurable_pull hG σ)
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply (Measure.ae_ae_comm hm).mpr
  exact (CuspSliceAE.slice_ae (q := q) hF hG h σ).filter_mono
    (ae_mono (Measure.restrict_mono (fun y hy => ha.trans_le hy.1) le_rfl))

def scaledBox (σ : KloostermanCosets.SL2) (a b : ℝ) : Set UpperHalfPlane := scaling q σ • box a b

theorem scaledBox_compact (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) :
    IsCompact (scaledBox (q := q) σ a b) := (box_compact ha).image (continuous_const_smul _)

def massConstant (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) : ℝ :=
  b^2 * (transporters (q := q) (scaledBox (q := q) σ a b) (scaledBox_compact (q := q) σ ha)).card

theorem massConstant_nonneg (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) :
    0 ≤ massConstant (q := q) (b := b) σ ha := by unfold massConstant; positivity

/-- Explicit bounded squared-mass pullback from the original quotient norm to a local cusp band. -/
theorem mass_le (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ p, ENNReal.ofReal (‖pull (q := q) (representative χ f) σ p‖^2) ∂bandMeasure a b) ≤
      ENNReal.ofReal (massConstant (q := q) (b := b) σ ha * ‖f‖^2) := by
  apply (coordinate_mass_le (representative χ f) (measurable_representative χ f) σ ha hab).trans
  calc
    _ ≤ ENNReal.ofReal (b^2) * ((transporters (q := q) (scaledBox (q := q) σ a b)
        (scaledBox_compact (q := q) σ ha)).card * ∫⁻ z in HyperbolicQuotient.gamma0Domain q,
          ENNReal.ofReal (‖f z‖^2)) :=
      mul_le_mul' le_rfl (local_mass_le χ f (scaledBox (q := q) σ a b) (scaledBox_compact (q := q) σ ha))
    _ = _ := by
      rw [L2MassControl.lintegral_sq_norm]
      rw [ENNReal.ofReal_mul (massConstant_nonneg (q := q) (b := b) σ ha)]
      simp only [massConstant,ENNReal.ofReal_mul (sq_nonneg b),ENNReal.ofReal_natCast,mul_assoc]

theorem memLp_pull (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    MemLp (pull (q := q) (representative χ f) σ) 2 (bandMeasure a b) :=
  L2MassControl.memLp_of_mass_le ((measurable_pull (measurable_representative χ f) σ).aestronglyMeasurable)
    (mass_le χ f σ ha hab)

/-- Actual local chart restriction, well defined on the original quotient class. -/
def restrictionLinear (χ : DirichletCharacter ℂ q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : DomainL2 q →ₗ[ℂ] Lp ℂ 2 (bandMeasure a b) where
  toFun f := (memLp_pull χ f σ ha hab).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_pull χ (f+g) σ ha hab).coeFn_toLp,
      (memLp_pull χ f σ ha hab).coeFn_toLp,(memLp_pull χ g σ ha hab).coeFn_toLp,
      Lp.coeFn_add ((memLp_pull χ f σ ha hab).toLp _) ((memLp_pull χ g σ ha hab).toLp _),
      pull_ae (q := q) (measurable_representative χ (f+g))
        ((measurable_representative χ f).add (measurable_representative χ g))
        (representative_add χ f g) σ ha] with p hfg hf hg hsum hp
    simpa only [hfg,hsum,Pi.add_apply,hf,hg,pull] using hp
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_pull χ (c • f) σ ha hab).coeFn_toLp,
      (memLp_pull χ f σ ha hab).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_pull χ f σ ha hab).toLp _),
      pull_ae (q := q) (measurable_representative χ (c • f))
        (measurable_const.smul (measurable_representative χ f))
        (representative_smul χ c f) σ ha] with p hcf hf hsmul hp
    change pull (q := q) (representative χ (c • f)) σ p = c • pull (q := q) (representative χ f) σ p at hp
    simpa only [hcf,hsmul,Pi.smul_apply,hf,RingHom.id_apply] using hp

/-- Bounded genuine local cusp restriction, with a uniform-in-f explicit finite bound. -/
def restriction (χ : DirichletCharacter ℂ q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : DomainL2 q →L[ℂ] Lp ℂ 2 (bandMeasure a b) :=
  (restrictionLinear χ σ ha hab).mkContinuous (massConstant (q := q) (b := b) σ ha+1) (fun f =>
    L2MassControl.norm_le_of_mass_le (memLp_pull χ f σ ha hab) (massConstant_nonneg σ ha)
      (norm_nonneg f) (mass_le χ f σ ha hab))

theorem restriction_ae (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    restriction χ σ ha hab f =ᵐ[bandMeasure a b] pull (q := q) (representative χ f) σ :=
  (memLp_pull χ f σ ha hab).coeFn_toLp

/-- Any measurable genuine equivariant representative gives the same local restriction class. -/
theorem restriction_representative (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hFA : ∀ g : HyperbolicQuotient.effectiveGamma0 q, ∀ z,
      F (g • z) = EffectiveNebentypus.character χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q)))
    (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    restriction χ σ ha hab (hFL.toLp F) =ᵐ[bandMeasure a b] pull (q := q) F σ := by
  have he : representative χ (hFL.toLp F) =ᵐ[volume] F := by
    apply (EquivariantDomainL2.ae_domain_iff (EffectiveNebentypus.character χ)
      (representative_automorphic χ _) hFA).mp
    exact (representative_ae_domain χ _).trans hFL.coeFn_toLp
  exact (restriction_ae χ _ σ ha hab).trans
    (pull_ae (q := q) (measurable_representative χ _) hFm he σ ha)

end DirichletWeylBound.CuspBandRestriction
