module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFERawTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFEGeometryDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualInfiniteModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSignSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedAFEOffDiagonalSeries
open Complex WeightedAFERawTerms WeightedAFERawIndex
open scoped ComplexConjugate
variable (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Existing genuine joint absolute bound, restricted to one raw sign. -/
lemma summable_raw (hT : 1≤T) (b : Bool) :
    Summable (fun v : PositivePowerLattice.Index => ‖UncutModulusDecay.term χ T b v‖) := by
  apply (ActualInfiniteModulus.summable_mass χ hT).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro v
  cases b <;> nlinarith [norm_nonneg (UncutModulusDecay.term χ T false v),
    norm_nonneg (UncutModulusDecay.term χ T true v)]

/-- Absolute convergence holds jointly before arithmetic/modulus interchange. -/
lemma summable_joint (hT : 1≤T) (b : Bool) :
    Summable (fun u : EisensteinAFE.CubicIndex q×ℕ+ => ‖term T χ b u‖) := by
  simpa only [identity T χ hT,norm_mul,norm_conj,Function.comp_def] using
    ((summable_raw T χ hT b).comp_injective joint_injective).mul_left ‖factor b‖

lemma zero_off_support (b : Bool) (v : PositivePowerLattice.Index) (hv : ¬v.2.1.val.Coprime q) :
    UncutModulusDecay.term χ T b v=0 := by
  simp only [UncutModulusDecay.term,UncutPrimalTerms.term,ite_eq_right hv]

lemma joint_identity (hT : 1≤T) (b : Bool) :
    (∑'u : EisensteinAFE.CubicIndex q×ℕ+,term T χ b u)=
      factor b*conj (OriginalSignSeries.value χ T b) := by
  simp_rw [identity T χ hT]
  rw [tsum_mul_left,←conj_tsum,tsum_joint _ (zero_off_support T χ b)]
  rfl

/-- Real arithmetic/modulus cutoffs retain the same exact conjugation and constants. -/
lemma weighted_identity (hT : 1≤T) (b : Bool) (w : PositivePowerLattice.Index→ℝ) :
    (∑'u : EisensteinAFE.CubicIndex q×ℕ+, (w (joint u):ℂ)*term T χ b u)=
      factor b*conj (∑'v : PositivePowerLattice.Index,(w v:ℂ)*UncutModulusDecay.term χ T b v) := by
  have he (u : EisensteinAFE.CubicIndex q×ℕ+) : (w (joint u):ℂ)*term T χ b u=
      factor b*conj ((w (joint u):ℂ)*UncutModulusDecay.term χ T b (joint u)) := by
    rw [WeightedAFERawTerms.identity T χ hT,map_mul,Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [tsum_mul_left,←conj_tsum]
  congr 2
  apply tsum_joint (q:=q) (fun v => (w v:ℂ)*UncutModulusDecay.term χ T b v)
  intro v hv
  rw [zero_off_support T χ b v hv,mul_zero]

/-- The actual arithmetic row sum is precisely the corresponding sign in the trace. -/
lemma row_identity (b : Bool) (p : EisensteinAFE.CubicIndex q) :
    (∑'r:ℕ+,term T χ b (p,r))=
      if b then WeightedAFEGeometryDecomposition.minus T χ p
      else WeightedAFEGeometryDecomposition.plus T χ p := by
  cases b <;> simp only [term,Bool.false_eq_true,ite_false,ite_true,tsum_div_const,tsum_mul_left,
    WeightedAFEGeometryDecomposition.plus,WeightedAFEGeometryDecomposition.minus]

/-- Both possible orders of the actual arithmetic and modulus sums agree, by genuine joint L1. -/
lemma interchange (hT : 1≤T) (b : Bool) :
    (∑'p:EisensteinAFE.CubicIndex q,∑'r:ℕ+,term T χ b (p,r))=
      ∑'r:ℕ+,∑'p:EisensteinAFE.CubicIndex q,term T χ b (p,r) :=
  (Summable.tsum_comm (f:=fun p r=>term T χ b (p,r)) (summable_joint T χ hT b).of_norm).symm

lemma identity (hT : 1≤T) (b : Bool) :
    (∑'p:EisensteinAFE.CubicIndex q,if b then WeightedAFEGeometryDecomposition.minus T χ p
      else WeightedAFEGeometryDecomposition.plus T χ p)=factor b*conj (OriginalSignSeries.value χ T b) := by
  simp_rw [←row_identity]
  rw [←(summable_joint T χ hT b).of_norm.tsum_prod,joint_identity T χ hT]

end DirichletWeylBound.WeightedAFEOffDiagonalSeries
