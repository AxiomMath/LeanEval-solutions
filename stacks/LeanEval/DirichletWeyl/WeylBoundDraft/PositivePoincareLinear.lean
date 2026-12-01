module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveComplexL2Tests
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareDomainL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositivePoincareLinear
open Complex MeasureTheory CompactQuotientL2 PositiveComplexL2Tests
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- The actual original zero-mode Poincare class of a genuine positive compact test. -/
def value (f : space) : DomainL2 q :=
  PoincareDomainL2.value χ 0 f.val (continuous f) (lower_pos f) (support_bounds f)

lemma value_ae (f : space) : (value χ f : UpperHalfPlane → ℂ)
    =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)] PoincareSeries.series χ 0 f.val :=
  PoincareDomainL2.value_ae χ 0 f.val (continuous f) (lower_pos f) (support_bounds f)

lemma series_add (f g : space) (z : UpperHalfPlane) :
    PoincareSeries.series χ 0 (f+g).val z =
      PoincareSeries.series χ 0 f.val z+PoincareSeries.series χ 0 g.val z := by
  have ht : ∀ x, PoincareSeries.term χ 0 (f+g).val x z =
      PoincareSeries.term χ 0 f.val x z+PoincareSeries.term χ 0 g.val x z := by
    intro x
    simp only [PoincareSeries.term_out,PoincareSeries.matrixTerm,PoincareSeries.seed,
      Submodule.coe_add,Pi.add_apply,mul_add]
  simp only [PoincareSeries.series,ht]
  exact (PoincareSeries.summable_term χ 0 f.val (lower_pos f) (fun _ hy => zero_below f hy) z).tsum_add
    (PoincareSeries.summable_term χ 0 g.val (lower_pos g) (fun _ hy => zero_below g hy) z)

lemma series_smul (c : ℂ) (f : space) (z : UpperHalfPlane) :
    PoincareSeries.series χ 0 (c • f).val z = c • PoincareSeries.series χ 0 f.val z := by
  have ht : ∀ x, PoincareSeries.term χ 0 (c • f).val x z = c*PoincareSeries.term χ 0 f.val x z := by
    intro x
    simp only [PoincareSeries.term_out,PoincareSeries.matrixTerm,PoincareSeries.seed,
      Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [PoincareSeries.series,ht,smul_eq_mul,tsum_mul_left]

/-- Actual Poincare summation is complex linear on positive compact continuous tests. -/
def linear : space →ₗ[ℂ] DomainL2 q where
  toFun := value χ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [value_ae χ (f+g),value_ae χ f,value_ae χ g,Lp.coeFn_add (value χ f) (value χ g)] with z ha hf hg hs
    rw [ha,hs,Pi.add_apply,hf,hg]
    exact series_add χ f g z
  map_smul' c f := by
    change value χ (c • f) = c • value χ f
    apply Lp.ext
    filter_upwards [value_ae χ (c • f),value_ae χ f,Lp.coeFn_smul c (value χ f)] with z hc hf hs
    rw [hc,hs,Pi.smul_apply,hf]
    exact series_smul χ c f z

/-- Exactly P0(y*f), with dy as source measure and original hyperbolic quotient target. -/
def normalized : space →ₗ[ℂ] DomainL2 q := (linear χ).comp heightMul

lemma normalized_ae (f : space) : (normalized χ f : UpperHalfPlane → ℂ)
    =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
      PoincareSeries.series χ 0 (fun y => (y:ℂ)*f.val y) := value_ae χ (heightMul f)

/-- Characterization using any valid original continuous positive-support certificate. -/
lemma value_eq (f : space) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support f.val ⊆ Set.Icc a b) :
    value χ f = PoincareDomainL2.value χ 0 f.val (continuous f) ha hs := by
  apply Lp.ext
  exact (value_ae χ f).trans (PoincareDomainL2.value_ae χ 0 f.val (continuous f) ha hs).symm

end DirichletWeylBound.PositivePoincareLinear
