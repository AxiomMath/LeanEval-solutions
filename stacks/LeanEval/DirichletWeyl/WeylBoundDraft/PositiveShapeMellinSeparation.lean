module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortMellinSeparation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.PositiveShapeMellinSeparation
open ShortExponentialMultiplier CubicPhaseMellin ShortMellinSeparation

/-- Exact scalar Mellin inversion at any positive residual shape. -/
lemma inversion {η : ℝ→ℂ}{a b : ℝ}(hη : ContDiff ℝ ∞ η)(ha : 0<a)
    (hs : Function.support η⊆Icc a b){x z : ℝ}(hx : 0<x)(hz : 0<z)(P : ℝ) :
    phaseProfile η P (x*z)=∫y : ℝ,character x y*character z y*kernel η P y := by
  rw [ShortExponentialMultiplier.inversion hη ha hs (mul_pos hx hz) P]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [←character_mul hx hz]
  rfl

/-- The true separated scalar kernel admits an absolute product majorant for every measurable
shape and integrable actual amplitude. -/
lemma integrable_joint {α : Type*}[MeasurableSpace α]{μ : Measure α}[SFinite μ]
    {g : α→ℂ}{shape : α→ℝ}{η : ℝ→ℂ}{a b : ℝ}
    (hg : Integrable g μ)(hshape : Measurable shape)(hη : ContDiff ℝ ∞ η)(ha : 0<a)
    (hs : Function.support η⊆Icc a b)(P x : ℝ) :
    Integrable (fun p : α×ℝ=>g p.1*kernel η P p.2*(character x p.2*character (shape p.1) p.2)) (μ.prod volume) := by
  have hm : Measurable (fun p : α×ℝ=>character x p.2*character (shape p.1) p.2) :=
    (measurable_character.comp (measurable_const.prodMk measurable_snd)).mul
      (measurable_character.comp ((hshape.comp measurable_fst).prodMk measurable_snd))
  have hn (p : α×ℝ) : ‖character x p.2*character (shape p.1) p.2‖≤(1:ℝ) := by
    rw [norm_mul,norm_character,norm_character]
    norm_num
  have h := (hg.mul_prod (integrable_kernel hη ha hs P)).bdd_mul hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hn)
  convert h using 1
  funext p
  ring

/-- Exact extra-frequency synthesis for any measurable positive residual shape. -/
theorem integral_eq {α : Type*}[MeasurableSpace α]{μ : Measure α}[SFinite μ]
    {g : α→ℂ}{shape : α→ℝ}{η : ℝ→ℂ}{a b : ℝ}
    (hg : Integrable g μ)(hshape : Measurable shape)(hpos : ∀v,0<shape v)
    (hη : ContDiff ℝ ∞ η)(ha : 0<a)(hs : Function.support η⊆Icc a b)
    {x : ℝ}(hx : 0<x)(P : ℝ) :
    (∫v,phaseProfile η P (x*shape v)*g v ∂μ)=
      ∫y : ℝ,character x y*kernel η P y*(∫v,character (shape v) y*g v ∂μ) := by
  have hp (v : α) : phaseProfile η P (x*shape v)*g v=
      ∫y : ℝ,g v*kernel η P y*(character x y*character (shape v) y) := by
    rw [inversion hη ha hs hx (hpos v) P,←integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  simp_rw [hp]
  rw [integral_integral_swap (integrable_joint hg hshape hη ha hs P x)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  ring

end DirichletWeylBound.PositiveShapeMellinSeparation
