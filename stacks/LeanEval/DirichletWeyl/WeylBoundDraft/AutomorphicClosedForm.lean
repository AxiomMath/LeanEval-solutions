module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicDirichletForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClosedGradientGraph
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AutomorphicClosedForm
open HyperbolicQuotient CompactQuotientL2 WeightedGradientL2 WeightedTestForm
open AutomorphicDirichletForm
open scoped Topology ComplexConjugate
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- The closure of the actual quotient Dirichlet gradient graph in the Hilbert product. -/
def closedGraph : ClosedSubmodule ℂ (ClosedGradientGraph.ProductSpace (DomainL2 q) (GradientSpace q)) :=
  ⟨ClosedGradientGraph.graph (testDomain ρ hρ) (domainGradient ρ hρ),
    ClosedGradientGraph.graph_isClosed _ _⟩

abbrev FormDomain := closedGraph ρ hρ

/-- Graph norm completeness is inherited from the actual closed graph. -/
instance formComplete : CompleteSpace (FormDomain ρ hρ) := inferInstanceAs
  (CompleteSpace (ClosedGradientGraph.graph (testDomain ρ hρ) (domainGradient ρ hρ)))

def inclusion : FormDomain ρ hρ →L[ℂ] DomainL2 q :=
  ClosedGradientGraph.value (testDomain ρ hρ) (domainGradient ρ hρ)

def closedGradient : FormDomain ρ hρ →L[ℂ] GradientSpace q :=
  ClosedGradientGraph.gradient (testDomain ρ hρ) (domainGradient ρ hρ)

def testInclusion : testDomain ρ hρ →ₗ[ℂ] FormDomain ρ hρ :=
  ClosedGradientGraph.core (testDomain ρ hρ) (domainGradient ρ hρ)

def closedEnergy (u v : FormDomain ρ hρ) : ℂ :=
  inner ℂ (closedGradient ρ hρ v) (closedGradient ρ hρ u)

theorem inclusion_injective : Function.Injective (inclusion ρ hρ) :=
  ClosedGradientGraph.value_injective _ _ (gradient_closable ρ hρ)

theorem inclusion_denseRange [NeZero q] : DenseRange (inclusion ρ hρ) :=
  ClosedGradientGraph.value_denseRange _ _ (dense_domain ρ hρ)

theorem tests_dense_graphNorm : DenseRange (testInclusion ρ hρ) :=
  ClosedGradientGraph.core_denseRange _ _

@[simp] theorem inclusion_test (f : testDomain ρ hρ) :
    inclusion ρ hρ (testInclusion ρ hρ f) = f.val := rfl

@[simp] theorem gradient_test (f : testDomain ρ hρ) :
    closedGradient ρ hρ (testInclusion ρ hρ f) = domainGradient ρ hρ f := rfl

/-- Exact agreement with the already proved literal dxdy test form. -/
theorem energy_test (f g : testDomain ρ hρ) :
    closedEnergy ρ hρ (testInclusion ρ hρ f) (testInclusion ρ hρ g) = form ρ hρ f g := rfl

theorem graph_norm (u : FormDomain ρ hρ) :
    ‖u‖^2 = ‖inclusion ρ hρ u‖^2 + ‖closedGradient ρ hρ u‖^2 :=
  ClosedGradientGraph.norm_sq _ _ u

theorem energy_self (u : FormDomain ρ hρ) :
    closedEnergy ρ hρ u u = (‖closedGradient ρ hρ u‖^2 : ℝ) := by
  simpa only [closedEnergy, Complex.ofReal_pow] using!
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (closedGradient ρ hρ u)

theorem energy_continuous :
    Continuous (fun p : FormDomain ρ hρ × FormDomain ρ hρ => closedEnergy ρ hρ p.1 p.2) :=
  ((closedGradient ρ hρ).continuous.comp continuous_snd).inner
    ((closedGradient ρ hρ).continuous.comp continuous_fst)

theorem energy_add_left (u v w : FormDomain ρ hρ) :
    closedEnergy ρ hρ (u+v) w = closedEnergy ρ hρ u w + closedEnergy ρ hρ v w := by
  simp only [closedEnergy, map_add, inner_add_right]

theorem energy_smul_left (c : ℂ) (u v : FormDomain ρ hρ) :
    closedEnergy ρ hρ (c • u) v = c * closedEnergy ρ hρ u v := by
  simp only [closedEnergy, map_smul, inner_smul_right]

theorem energy_hermitian (u v : FormDomain ρ hρ) :
    closedEnergy ρ hρ u v = conj (closedEnergy ρ hρ v u) :=
  (inner_conj_symm _ _).symm

end DirichletWeylBound.AutomorphicClosedForm
