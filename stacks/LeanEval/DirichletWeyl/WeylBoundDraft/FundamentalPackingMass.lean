module
public import Mathlib.MeasureTheory.Group.FundamentalDomain

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.FundamentalPackingMass
open MeasureTheory Set
open scoped ENNReal Pointwise
variable {G α : Type*} [Group G] [Countable G] [MeasurableSpace α]
  [MulAction G α] [MeasurableConstSMul G α] {μ : Measure α}
  [SMulInvariantMeasure G α μ] {D S : Set α}

/-- A measurable packing in an actual group fundamental domain has no more invariant mass. -/
theorem lintegral_le (hD : IsFundamentalDomain G D μ) (hS : MeasurableSet S)
    (hpack : Pairwise (fun g h : G => Disjoint (g • S) (h • S)))
    (f : α → ℝ≥0∞) (hf : ∀ g : G, ∀ x, f (g • x)=f x) :
    (∫⁻x in S,f x ∂μ)≤∫⁻x in D,f x ∂μ := by
  rw [hD.setLIntegral_eq_tsum' f S]
  simp_rw [hf]
  have hd : Pairwise (fun g h : G => Disjoint (g • S ∩ D) (h • S ∩ D)) := by
    intro g h hgh
    exact (hpack hgh).mono Set.inter_subset_left Set.inter_subset_left
  have hm (g : G) : NullMeasurableSet (g • S ∩ D) μ :=
    (hS.const_smul g).nullMeasurableSet.inter hD.nullMeasurableSet
  rw [← lintegral_iUnion₀ hm (hd.mono fun _ _ h => h.aedisjoint)]
  exact lintegral_mono_set (Set.iUnion_subset fun _ => Set.inter_subset_right)

end DirichletWeylBound.FundamentalPackingMass
