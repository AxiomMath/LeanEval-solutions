module
public import LeanEval.DirichletWeyl.WeylBoundDraft.Rellich.H1
import Mathlib.MeasureTheory.Measure.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean
open MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩
variable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- The genuine compact smooth graph is contained in its closure. -/
theorem graph_mem_h1 (f : C1c (E := E)) :
    graph (μ := μ) f ∈ h1 (μ := μ) (E := E) :=
  (LinearMap.range (graph (μ := μ) (E := E))).le_topologicalClosure ⟨f, rfl⟩

/-- Bundled inclusion of the original smooth core. -/
def coreToH1 : C1c (E := E) →ₗ[ℝ] h1 (μ := μ) (E := E) :=
  (graph (μ := μ) (E := E)).codRestrict _ (graph_mem_h1 μ)

@[simp] theorem h1ToL2_coreToH1 (f : C1c (E := E)) :
    h1ToL2 (μ := μ) (coreToH1 μ f) = toL2 (μ := μ) f := rfl

@[simp] theorem h1ToL2Grad_coreToH1 (f : C1c (E := E)) :
    h1ToL2Grad (μ := μ) (coreToH1 μ f) = toL2Grad (μ := μ) f := rfl

/-- The Euclidean graph uses the maximum of the two actual L² coordinate norms. -/
theorem norm_coreToH1 (f : C1c (E := E)) :
    ‖coreToH1 μ f‖ = max ‖toL2 (μ := μ) f‖ ‖toL2Grad (μ := μ) f‖ := rfl

/-- Separate value and gradient estimates bound the genuine graph vector. -/
theorem norm_coreToH1_le (f : C1c (E := E)) {C : ℝ}
    (hv : ‖toL2 (μ := μ) f‖ ≤ C) (hg : ‖toL2Grad (μ := μ) f‖ ≤ C) :
    ‖coreToH1 μ f‖ ≤ C := max_le hv hg

/-- A limit of the actual smooth value/gradient pairs belongs to the original graph closure. -/
theorem mem_h1_of_graph_tendsto (f : ℕ → C1c (E := E))
    (v : Lp ℝ 2 μ × Lp E 2 μ)
    (h : Tendsto (fun n => graph (μ := μ) (f n)) atTop (𝓝 v)) :
    v ∈ h1 (μ := μ) (E := E) :=
  (isClosed_h1 (μ := μ) (E := E)).mem_of_tendsto h
    (Eventually.of_forall (fun n => graph_mem_h1 μ (f n)))

/-- Coordinate convergence is sufficient for the same graph closure membership. -/
theorem mem_h1_of_value_gradient_tendsto (f : ℕ → C1c (E := E))
    (v : Lp ℝ 2 μ) (g : Lp E 2 μ)
    (hv : Tendsto (fun n => toL2 (μ := μ) (f n)) atTop (𝓝 v))
    (hg : Tendsto (fun n => toL2Grad (μ := μ) (f n)) atTop (𝓝 g)) :
    (v, g) ∈ h1 (μ := μ) (E := E) :=
  mem_h1_of_graph_tendsto μ f (v, g) (hv.prodMk_nhds hg)

end RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean
