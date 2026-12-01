module
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Analysis.Normed.Group.Uniform

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SubgroupPeriodizationTrace
open QuotientGroup
variable {G : Type*} [Group G] (K H : Subgroup G) (hKH : K≤H)

/-- Exact nesting of right cosets, with the same inverse representatives as quotient domains. -/
def nested : (G ⧸ H) × Quotient (rightRel (K.subgroupOf H)) ≃ Quotient (rightRel K) :=
  (Equiv.prodCongr (Equiv.refl _) (quotientRightRelEquivQuotientLeftRel _)).trans
    ((Subgroup.quotientEquivProdOfLE hKH).symm.trans
      (quotientRightRelEquivQuotientLeftRel K).symm)

lemma nested_mk (c : G ⧸ H) (h : H) :
    nested K H hKH (c,Quotient.mk _ h)=Quotient.mk (rightRel K) ((h:G)*c.out⁻¹) := by
  change Quotient.mk (rightRel K) ((c.out*(h:G)⁻¹)⁻¹)=_
  simp

/-- Absolutely convergent right-coset periodization is the iterated actual subgroup trace. -/
theorem trace_tsum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (f : Quotient (rightRel K) → E)
    (hf : Summable f) :
    (∑' u, f u)=∑' c : G ⧸ H, ∑' u : Quotient (rightRel (K.subgroupOf H)),
      f (nested K H hKH (c,u)) := by
  rw [←(nested K H hKH).tsum_eq f]
  exact ((hf.comp_injective (nested K H hKH).injective).tsum_prod)

end DirichletWeylBound.SubgroupPeriodizationTrace
