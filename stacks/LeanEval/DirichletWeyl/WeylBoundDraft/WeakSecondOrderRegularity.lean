module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPositiveTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Covering.Besicovitch
import LeanEval.DirichletWeyl.WeylBoundDraft.AffineWeakKernel
import LeanEval.DirichletWeyl.WeylBoundDraft.PrimitiveWeakEquation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.WeakSecondOrderRegularity
open Set MeasureTheory CompactPositiveTest PositivePrimitive
open scoped Topology ContDiff

/-- The continuous representative reconstructed from a genuine second weak derivative. -/
@[expose] def representative (g : ℝ → ℂ) (A B : ℂ) (y : ℝ) : ℂ :=
  primitive (primitive g) y + y • A + B

/-- Double primitive plus affine distributional kernel, globally on all positive heights. -/
theorem ae_representative {m g : ℝ → ℂ}
    (hm : LocallyIntegrableOn m (Ioi 0)) (hg : LocallyIntegrableOn g (Ioi 0))
    (hw : ∀ φ : ℝ → ℝ, Good φ →
      (∫ x, deriv (deriv φ) x • m x) = ∫ x, φ x • g x) :
    ∃ A B : ℂ, m =ᵐ[volume.restrict (Ioi (0:ℝ))] representative g A B := by
  have hq := PositivePrimitive.locallyIntegrableOn (PositivePrimitive.locallyIntegrableOn hg)
  have hz : ∀ φ : ℝ → ℝ, Good φ →
      ∫ x, deriv (deriv φ) x • (m x - primitive (primitive g) x) = 0 := by
    intro φ hφ
    have hd := PrimitiveWeakEquation.derivative_good (PrimitiveWeakEquation.derivative_good hφ)
    simp only [smul_sub]
    rw [integral_sub (PositiveTestSpace.integrable_pair hm hd)
      (PositiveTestSpace.integrable_pair hq hd), hw φ hφ, PrimitiveWeakEquation.second hg hφ, sub_self]
  obtain ⟨A,B,he⟩ := AffineWeakKernel.classify (hm.sub hq) hz
  refine ⟨A,B,?_⟩
  filter_upwards [he] with y hy
  change m y - primitive (primitive g) y = y • A + B at hy
  change m y = primitive (primitive g) y + y • A + B
  calc
    m y = (y • A + B) + primitive (primitive g) y := sub_eq_iff_eq_add.mp hy
    _ = _ := by abel

/-- Every genuine weak scalar second-order equation with continuous potential has a classical C²
representative. No smoothness of the original measurable function is assumed. -/
theorem exists_classical {m V : ℝ → ℂ} (hm : LocallyIntegrableOn m (Ioi 0))
    (hV : ContinuousOn V (Ioi 0))
    (hw : ∀ φ : ℝ → ℝ, Good φ →
      (∫ x, deriv (deriv φ) x • m x) = ∫ x, φ x • (V x * m x)) :
    ∃ f : ℝ → ℂ, ContDiffOn ℝ 2 f (Ioi 0) ∧
      m =ᵐ[volume.restrict (Ioi (0:ℝ))] f ∧
      ∀ y : ℝ, 0 < y → HasDerivAt (deriv f) (V y * f y) y := by
  let g : ℝ → ℂ := fun y => V y * m y
  have hg : LocallyIntegrableOn g (Ioi 0) := hm.continuousOn_mul hV isOpen_Ioi.isLocallyClosed
  obtain ⟨A,B,he⟩ := ae_representative hm hg hw
  let f := representative g A B
  have hPc := PositivePrimitive.continuousOn hg
  have hQc := PositivePrimitive.continuousOn (PositivePrimitive.locallyIntegrableOn hg)
  have hfc : ContinuousOn f (Ioi 0) := (hQc.add (continuousOn_id.smul continuousOn_const)).add continuousOn_const
  have hVf : ContinuousOn (fun y => V y * f y) (Ioi 0) := hV.mul hfc
  have hge : g =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun y => V y * f y) :=
    he.mono (fun y hy => congrArg (fun z => V y * z) hy)
  have hFd (y : ℝ) (hy : 0 < y) : HasDerivAt f (primitive g y + A) y := by
    have h := ((PositivePrimitive.hasDerivAt hPc hy).add ((hasDerivAt_id y).smul_const A)).add_const B
    change HasDerivAt (fun x => primitive (primitive g) x + x • A + B) (primitive g y + A) y
    simpa only [one_smul, Pi.add_apply, id_eq] using h
  have hPd (y : ℝ) (hy : 0 < y) : HasDerivAt (primitive g) (V y * f y) y := by
    apply (PositivePrimitive.hasDerivAt hVf hy).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with x hx
    exact PositivePrimitive.congr hge hx
  have hDD (y : ℝ) (hy : 0 < y) : HasDerivAt (deriv f) (V y * f y) y := by
    apply ((hPd y hy).add_const A).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with x hx
    exact (hFd x hx).deriv
  have h2 : ContDiffOn ℝ 2 f (Ioi 0) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
    refine ⟨fun y hy => (hFd y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
    refine ⟨fun y hy => (hDD y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    apply contDiffOn_zero.mpr
    exact hVf.congr (fun y hy => (hDD y hy).deriv)
  exact ⟨f,h2,he,hDD⟩

end DirichletWeylBound.WeakSecondOrderRegularity
