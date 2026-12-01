module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowScalarGramCore
import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BoundaryFiniteNorm
open Classical Complex
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι]

/-- The genuine counting-measure squared norm, rather than the function supremum norm. -/
def squared (K : ι→ℂ) : ℝ := ∑ x,‖K x‖^2

lemma nonneg (K : ι→ℂ) : 0≤squared K :=
  Finset.sum_nonneg (fun x _=>sq_nonneg (‖K x‖))

lemma scale (K : ι→ℂ) (z : ℂ) :
    squared (fun x=>z*K x)=‖z‖^2*squared K := by
  simp only [squared,norm_mul,mul_pow,Finset.mul_sum]

/-- Unit normalization with the actual finite Euclidean length. -/
def normalized (K : ι→ℂ) : ι→ℂ :=
  fun x=>(Real.sqrt (squared K):ℂ)⁻¹*K x

lemma normalized_squared (K : ι→ℂ) (hK : 0<squared K) :
    squared (normalized K)=1 := by
  change squared (fun x=>(Real.sqrt (squared K):ℂ)⁻¹*K x)=1
  rw [scale,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt hK.le,inv_mul_cancel₀ hK.ne']

lemma euclidean_norm_sq (K : ι→ℂ) :
    ‖(WithLp.toLp 2 K : EuclideanSpace ℂ ι)‖^2=squared K :=
  EuclideanSpace.norm_sq_eq _

lemma normalized_norm (K : ι→ℂ) (hK : 0<squared K) :
    ‖(WithLp.toLp 2 (normalized K) : EuclideanSpace ℂ ι)‖=1 := by
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (squared (normalized K))=1
  rw [normalized_squared K hK,Real.sqrt_one]

lemma ne_zero (K : ι→ℂ) (hK : 0<squared K) : K≠0 := by
  intro h
  simp only [h,squared,Pi.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
    Finset.sum_const_zero,lt_self_iff_false] at hK

/-- Identification with the existing literal residue Gram. -/
lemma gram_self {q : ℕ} [NeZero q] (K : ZMod q×ZMod q→ℂ) :
    FiniteRowScalarGram.value (fun c d=>K (c,d)) (fun c d=>K (c,d))=(squared K:ℂ) := by
  simp only [FiniteRowScalarGram.value,squared,Fintype.sum_prod_type,
    Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]

end DirichletWeylBound.BoundaryFiniteNorm
