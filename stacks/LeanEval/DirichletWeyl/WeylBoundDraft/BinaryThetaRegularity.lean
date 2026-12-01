module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaDecay
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaRegularity
open Complex UpperHalfPlane Set Filter Asymptotics
open BinaryGaussianCoordinates BinaryPeriodicTheta BinaryGaussianBounds BinaryThetaDecay MultidimensionalPoisson
open scoped Topology

variable (q : ℕ) [NeZero q]

lemma continuousOn_Ici (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {a : ℝ} (ha : 0<a) :
    ContinuousOn (theta q A z) (Ici a) := by
  unfold theta
  apply continuousOn_tsum
    (u:=fun n : Fin 2→ℤ=>‖A (residues 2 q n)*Complex.exp
      (-((Real.pi*a:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))‖)
  · intro n
    fun_prop
  · exact (summable_theta q A z ha).norm
  · intro n t ht
    rw [norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Complex.norm_exp,Complex.norm_exp,Real.exp_le_exp]
    simp only [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    have hQ : 0≤quadratic z (latticePoint 2 1 n) := by rw [←norm_coordinates];positivity
    have h := mul_nonneg (show 0≤t-a from sub_nonneg.mpr ht) (mul_nonneg Real.pi_pos.le hQ)
    nlinarith

lemma continuousOn (A : (Fin 2→Fin q)→ℂ) (z : ℍ) : ContinuousOn (theta q A z) (Ioi 0) := by
  intro t ht
  change 0<t at ht
  exact ((continuousOn_Ici q A z (by linarith : 0<t/2)).continuousAt
    (Ici_mem_nhds (by linarith : t/2<t))).continuousWithinAt

lemma locallyIntegrableOn (A : (Fin 2→Fin q)→ℂ) (z : ℍ) :
    MeasureTheory.LocallyIntegrableOn (theta q A z) (Ioi 0) :=
  (continuousOn q A z).locallyIntegrableOn measurableSet_Ioi

/-- Genuine rapid decay of the full periodic theta after removing its exact zero vector. -/
lemma rapid (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (r : ℝ) :
    (fun t : ℝ=>theta q A z t-zeroTerm q A)=O[atTop] (fun t : ℝ=>t^r) := by
  have he : (fun t : ℝ=>theta q A z t-zeroTerm q A)=O[atTop]
      (fun t : ℝ=>Real.exp (-(Real.pi*gap z/2)*t)) := by
    apply isBigO_iff.mpr
    refine ⟨bound q A z,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm] using tail_bound q A z ht
  have hg := gap_pos z
  exact he.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity : 0<Real.pi*gap z/2) r).isBigO

end DirichletWeylBound.BinaryThetaRegularity
