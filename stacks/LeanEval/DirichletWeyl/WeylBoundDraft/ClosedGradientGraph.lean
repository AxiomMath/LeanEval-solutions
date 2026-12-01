module
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ClosedGradientGraph
open Filter
open scoped Topology
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev ProductSpace (H K : Type*) [NormedAddCommGroup H] [NormedAddCommGroup K] :=
  WithLp 2 (H × K)

@[expose] def first : ProductSpace H K →L[ℂ] H :=
  (ContinuousLinearMap.fst ℂ H K).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

@[expose] def second : ProductSpace H K →L[ℂ] K :=
  (ContinuousLinearMap.snd ℂ H K).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- The actual linear gradient graph, expressed in the Hilbert product norm. -/
@[expose] def graphMap (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) : D →ₗ[ℂ] ProductSpace H K :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toLinearMap.comp (D.subtype.prod A)

/-- Closure of the genuine gradient graph. -/
@[expose] def graph (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) : Submodule ℂ (ProductSpace H K) :=
  (graphMap D A).range.topologicalClosure

instance graph_complete [CompleteSpace H] [CompleteSpace K]
    (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) : CompleteSpace (graph D A) :=
  inferInstanceAs (CompleteSpace (graphMap D A).range.topologicalClosure)

@[expose] def core (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) : D →ₗ[ℂ] graph D A :=
  (graphMap D A).codRestrict (graph D A) (fun x =>
    (graphMap D A).range.le_topologicalClosure ⟨x,rfl⟩)

@[expose] def value (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) : graph D A →L[ℂ] H :=
  first.comp (graph D A).subtypeL

@[expose] def gradient (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) : graph D A →L[ℂ] K :=
  second.comp (graph D A).subtypeL

@[simp] theorem value_core (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) (x : D) :
    value D A (core D A x) = x.val := rfl

@[simp] theorem gradient_core (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) (x : D) :
    gradient D A (core D A x) = A x := rfl

theorem graph_isClosed (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) :
    IsClosed (graph D A : Set (ProductSpace H K)) :=
  (graphMap D A).range.isClosed_topologicalClosure

/-- Every closed graph vector is a limit of the original test graph. -/
theorem exists_core_sequence (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) (x : graph D A) :
    ∃ s : ℕ → D, Tendsto (fun n => graphMap D A (s n)) atTop (𝓝 x.val) := by
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp x.property
  choose t h using hs
  exact ⟨t, by simpa only [h] using ht⟩

/-- Actual sequential closability rules out a vertical vector in the graph closure. -/
theorem eq_zero_of_value_zero (D : Submodule ℂ H) (A : D →ₗ[ℂ] K)
    (hclose : ∀ s : ℕ → D, Tendsto (fun n => (s n).val) atTop (𝓝 0) →
      CauchySeq (fun n => A (s n)) → Tendsto (fun n => A (s n)) atTop (𝓝 0))
    {x : graph D A} (hx : value D A x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := exists_core_sequence D A x
  have hv : Tendsto (fun n => (s n).val) atTop (𝓝 0) := by
    have h := first.continuous.continuousAt.tendsto.comp hs
    change Tendsto (fun n => (s n).val) atTop (𝓝 (value D A x)) at h
    simpa only [hx] using h
  have hg : Tendsto (fun n => A (s n)) atTop (𝓝 (gradient D A x)) :=
    second.continuous.continuousAt.tendsto.comp hs
  have hz : gradient D A x = 0 := tendsto_nhds_unique hg (hclose s hv hg.cauchySeq)
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ H K).injective
  exact Prod.ext hx hz

theorem value_injective (D : Submodule ℂ H) (A : D →ₗ[ℂ] K)
    (hclose : ∀ s : ℕ → D, Tendsto (fun n => (s n).val) atTop (𝓝 0) →
      CauchySeq (fun n => A (s n)) → Tendsto (fun n => A (s n)) atTop (𝓝 0)) :
    Function.Injective (value D A) := by
  intro x y h
  apply sub_eq_zero.mp
  apply eq_zero_of_value_zero D A hclose
  rw [map_sub, h, sub_self]

theorem value_denseRange (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) (hD : Dense (D : Set H)) :
    DenseRange (value D A) := by
  apply hD.mono
  intro x hx
  exact ⟨core D A ⟨x,hx⟩,rfl⟩

theorem core_denseRange (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) :
    DenseRange (core D A) := by
  intro x
  obtain ⟨s, hs⟩ := exists_core_sequence D A x
  apply mem_closure_of_tendsto (f := fun n => core D A (s n)) (tendsto_subtype_rng.mpr hs)
  exact Filter.Eventually.of_forall fun n => ⟨s n,rfl⟩

theorem value_norm_le (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) (x : graph D A) :
    ‖value D A x‖ ≤ ‖x‖ := WithLp.norm_fst_le H x.val

theorem gradient_norm_le (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) (x : graph D A) :
    ‖gradient D A x‖ ≤ ‖x‖ := WithLp.norm_snd_le H x.val

theorem norm_sq (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) (x : graph D A) :
    ‖x‖^2 = ‖value D A x‖^2 + ‖gradient D A x‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 x.val

/-- The closed energy with the same first-slot-linear convention as the test form. -/
@[expose] def energy (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) (u v : graph D A) : ℂ :=
  inner ℂ (gradient D A v) (gradient D A u)

@[simp] theorem energy_core (D : Submodule ℂ H) (A : D →ₗ[ℂ] K) (u v : D) :
    energy D A (core D A u) (core D A v) = inner ℂ (A v) (A u) := rfl

end DirichletWeylBound.ClosedGradientGraph
