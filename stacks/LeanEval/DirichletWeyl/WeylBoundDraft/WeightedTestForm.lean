module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedGradientL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.EquivariantDomainL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedTestForm
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open CompactQuotientL2 WeightedCompactPoincare WeightedQuotientEnergy WeightedGradientL2
open MeasureTheory Complex Filter
open scoped Topology ContDiff ComplexConjugate
variable {q : ℕ}

theorem wseries_add (ρ : effectiveGamma0 q →* ℂ) (φ ψ : SmoothSeed) :
    wseries ρ (φ + ψ).val = wseries ρ φ.val + wseries ρ ψ.val := by
  funext z
  have hs (η : SmoothSeed) : Summable (fun g => wterm ρ η.val g z) := by
    obtain ⟨s, hs⟩ := wfinite_locally ρ η.property.1 z
    exact summable_of_ne_finset_zero hs.self_of_nhds
  change (∑' g, wterm ρ (φ + ψ).val g z) = _
  simp only [wterm, term, Submodule.coe_add, Pi.add_apply, mul_add]
  exact (hs φ).tsum_add (hs ψ)

theorem wseries_smul_seed (ρ : effectiveGamma0 q →* ℂ) (c : ℂ) (φ : SmoothSeed) :
    wseries ρ (c • φ).val = c • wseries ρ φ.val := by
  funext z
  simp only [wseries, wterm, term, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (ρ _ )⁻¹ c]
  exact tsum_mul_left

theorem value_add (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1) (φ ψ : SmoothSeed) :
    value ρ hρ (φ + ψ) = value ρ hρ φ + value ρ hρ ψ := by
  apply Lp.ext
  filter_upwards [(wseries_memLp ρ hρ (φ+ψ).property.1 (φ+ψ).property.2.continuous).coeFn_toLp,
    (wseries_memLp ρ hρ φ.property.1 φ.property.2.continuous).coeFn_toLp,
    (wseries_memLp ρ hρ ψ.property.1 ψ.property.2.continuous).coeFn_toLp,
    Lp.coeFn_add (value ρ hρ φ) (value ρ hρ ψ)] with z hsum hφ hψ hval
  rw [hval]
  change (value ρ hρ (φ+ψ)) z = (value ρ hρ φ) z + (value ρ hρ ψ) z
  calc
    _ = wseries ρ (φ+ψ).val z := hsum
    _ = wseries ρ φ.val z + wseries ρ ψ.val z := congrFun (wseries_add ρ φ ψ) z
    _ = _ := congrArg₂ (· + ·) hφ.symm hψ.symm

theorem value_smul (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1) (c : ℂ) (φ : SmoothSeed) :
    value ρ hρ (c • φ) = c • value ρ hρ φ := by
  apply Lp.ext
  filter_upwards [(wseries_memLp ρ hρ (c•φ).property.1 (c•φ).property.2.continuous).coeFn_toLp,
    (wseries_memLp ρ hρ φ.property.1 φ.property.2.continuous).coeFn_toLp,
    Lp.coeFn_smul c (value ρ hρ φ)] with z hsum hφ hval
  rw [hval]
  change (value ρ hρ (c • φ)) z = c • (value ρ hρ φ) z
  calc
    _ = wseries ρ (c • φ).val z := hsum
    _ = c • wseries ρ φ.val z := congrFun (wseries_smul_seed ρ c φ) z
    _ = _ := congrArg (c • ·) hφ.symm

/-- The actual derivative map does not depend on which seed represents a test class. -/
theorem gradient_eq_of_value_eq (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    {φ ψ : SmoothSeed} (h : value ρ hρ φ = value ρ hρ ψ) :
    gradient ρ hρ φ = gradient ρ hρ ψ := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left, inner_sub_right, green_inner, h]
  ring

theorem gradient_add (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1) (φ ψ : SmoothSeed) :
    gradient ρ hρ (φ + ψ) = gradient ρ hρ φ + gradient ρ hρ ψ := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    green_inner, value_add]
  ring

theorem gradient_smul (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1) (c : ℂ) (φ : SmoothSeed) :
    gradient ρ hρ (c • φ) = c • gradient ρ hρ φ := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    green_inner, value_smul]
  ring

/-- Linear map onto the genuine dense test classes. -/
def valueLinear (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1) : SmoothSeed →ₗ[ℂ] DomainL2 q where
  toFun := value ρ hρ
  map_add' := value_add ρ hρ
  map_smul' := value_smul ρ hρ

/-- The domain of the form is the actual range of compact smooth weighted Poincaré tests. -/
def testDomain (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1) : Submodule ℂ (DomainL2 q) :=
  (valueLinear ρ hρ).range

end DirichletWeylBound.WeightedTestForm
