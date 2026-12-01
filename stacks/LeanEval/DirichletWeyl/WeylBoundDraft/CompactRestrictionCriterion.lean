module
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Pseudo.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactRestrictionCriterion
open Set Metric Filter
open scoped Topology
variable {X A ι : Type*} [PseudoMetricSpace A]
variable {B : ι → Type*} [∀ i, PseudoMetricSpace (B i)]

/-- Finite local data control the full metric once the omitted tails are uniformly small.
The local total-boundedness and error hypotheses are explicit, so this theorem alone does
not assert compactness of any automorphic inclusion. -/
theorem totallyBounded_image (s : Set X) (f : X → A) (g : ∀ i, X → B i)
    (hlocal : ∀ i, TotallyBounded (g i '' s))
    (hcontrol : ∀ ε > (0:ℝ), ∃ i : ι, ∃ δ > (0:ℝ),
      ∀ x ∈ s, ∀ y ∈ s, dist (g i x) (g i y) < δ → dist (f x) (f y) < ε) :
    TotallyBounded (f '' s) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨i,δ,hδ,hcontrol⟩ := hcontrol ε hε
  obtain ⟨t,hts,ht,hcover⟩ := Metric.finite_approx_of_totallyBounded (hlocal i) δ hδ
  have hc : ∀ b : t, ∃ x ∈ s, g i x = b.val := fun b => hts b.property
  choose c hcs hcg using hc
  let := ht.fintype
  refine ⟨Set.range (fun b : t => f (c b)), Set.finite_range _, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨b,hbt,hb⟩ := Set.mem_iUnion₂.mp (hcover ⟨x,hx,rfl⟩)
  apply Set.mem_iUnion₂.mpr
  refine ⟨f (c ⟨b,hbt⟩), ⟨⟨b,hbt⟩,rfl⟩, ?_⟩
  apply hcontrol x hx (c ⟨b,hbt⟩) (hcs _)
  simpa only [hcg] using (Metric.mem_ball.mp hb)

/-- With complete codomain the full images have a convergent, hence Cauchy, subsequence. -/
theorem subsequence [CompleteSpace A] (s : Set X) (f : X → A) (g : ∀ i, X → B i)
    (hlocal : ∀ i, TotallyBounded (g i '' s))
    (hcontrol : ∀ ε > (0:ℝ), ∃ i : ι, ∃ δ > (0:ℝ),
      ∀ x ∈ s, ∀ y ∈ s, dist (g i x) (g i y) < δ → dist (f x) (f y) < ε)
    (u : ℕ → X) (hu : ∀ n, u n ∈ s) :
    ∃ a : A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => f (u (φ n))) atTop (𝓝 a) := by
  have hc := (totallyBounded_image s f g hlocal hcontrol).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨a,_,φ,hφ,ha⟩ := hc.tendsto_subseq (fun n => subset_closure ⟨u n,hu n,rfl⟩)
  exact ⟨a,φ,hφ,ha⟩

end DirichletWeylBound.CompactRestrictionCriterion
