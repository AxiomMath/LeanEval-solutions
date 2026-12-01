module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFERawTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEGeometryDecomposition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFEOffDiagonalSeries
open Complex WeightedShortAFERawTerms WeightedAFERawIndex
open scoped ComplexConjugate
variable (T Δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal raw series, already proved jointly absolutely convergent over all five indices. -/
def raw (b : Bool) : ℂ := ∑'v,AdmissibleShortPrimal.term χ b T Δ v

lemma summable_raw (hΔ : 1≤Δ) (hDT : Δ≤T) (b : Bool) :
    Summable (fun v : PositivePowerLattice.Index => ‖AdmissibleShortPrimal.term χ b T Δ v‖) :=
  AdmissibleShortModulus.summable_norm χ b hΔ hDT

/-- True joint arithmetic/modulus absolute convergence of the actual spectral offdiagonal. -/
lemma summable_joint (hΔ : 1≤Δ) (hDT : Δ≤T) (b : Bool) :
    Summable (fun u : EisensteinAFE.CubicIndex q×ℕ+ => ‖term T Δ χ b u‖) := by
  simpa only [WeightedShortAFERawTerms.identity T Δ χ hΔ hDT,norm_mul,norm_conj,Function.comp_def] using
    ((summable_raw T Δ χ hΔ hDT b).comp_injective joint_injective).mul_left ‖factor b‖

lemma zero_off_support (b : Bool) (v : PositivePowerLattice.Index) (hv : ¬v.2.1.val.Coprime q) :
    AdmissibleShortPrimal.term χ b T Δ v=0 := by
  simp only [AdmissibleShortPrimal.term,AdmissibleShortPrimal.fixedTerm,ite_eq_right hv]

lemma joint_identity (hΔ : 1≤Δ) (hDT : Δ≤T) (b : Bool) :
    (∑'u : EisensteinAFE.CubicIndex q×ℕ+,term T Δ χ b u)=factor b*conj (raw T Δ χ b) := by
  simp_rw [WeightedShortAFERawTerms.identity T Δ χ hΔ hDT]
  rw [tsum_mul_left,←conj_tsum,tsum_joint _ (zero_off_support T Δ χ b)]
  rfl

/-- Every literal real arithmetic/modulus cutoff keeps the same exact normalization. -/
lemma weighted_identity (hΔ : 1≤Δ) (hDT : Δ≤T) (b : Bool) (w : PositivePowerLattice.Index→ℝ) :
    (∑'u : EisensteinAFE.CubicIndex q×ℕ+, (w (joint u):ℂ)*term T Δ χ b u)=
      factor b*conj (∑'v : PositivePowerLattice.Index,(w v:ℂ)*AdmissibleShortPrimal.term χ b T Δ v) := by
  have he (u : EisensteinAFE.CubicIndex q×ℕ+) : (w (joint u):ℂ)*term T Δ χ b u=
      factor b*conj ((w (joint u):ℂ)*AdmissibleShortPrimal.term χ b T Δ (joint u)) := by
    rw [WeightedShortAFERawTerms.identity T Δ χ hΔ hDT,map_mul,Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [tsum_mul_left,←conj_tsum]
  congr 2
  apply tsum_joint (q:=q) (fun v => (w v:ℂ)*AdmissibleShortPrimal.term χ b T Δ v)
  intro v hv
  rw [zero_off_support T Δ χ b v hv,mul_zero]

lemma row_identity (b : Bool) (p : EisensteinAFE.CubicIndex q) :
    (∑'r:ℕ+,term T Δ χ b (p,r))=
      if b then WeightedShortAFEGeometryDecomposition.minus T Δ χ p
      else WeightedShortAFEGeometryDecomposition.plus T Δ χ p := by
  cases b <;> simp only [term,Bool.false_eq_true,ite_false,ite_true,tsum_div_const,tsum_mul_left,
    WeightedShortAFEGeometryDecomposition.plus,WeightedShortAFEGeometryDecomposition.minus]

/-- Actual arithmetic and modulus orders commute by the proved joint normsum. -/
lemma interchange (hΔ : 1≤Δ) (hDT : Δ≤T) (b : Bool) :
    (∑'p:EisensteinAFE.CubicIndex q,∑'r:ℕ+,term T Δ χ b (p,r))=
      ∑'r:ℕ+,∑'p:EisensteinAFE.CubicIndex q,term T Δ χ b (p,r) :=
  (Summable.tsum_comm (f:=fun p r=>term T Δ χ b (p,r)) (summable_joint T Δ χ hΔ hDT b).of_norm).symm

lemma identity (hΔ : 1≤Δ) (hDT : Δ≤T) (b : Bool) :
    (∑'p:EisensteinAFE.CubicIndex q,if b then WeightedShortAFEGeometryDecomposition.minus T Δ χ p
      else WeightedShortAFEGeometryDecomposition.plus T Δ χ p)=factor b*conj (raw T Δ χ b) := by
  simp_rw [←row_identity]
  rw [←(summable_joint T Δ χ hΔ hDT b).of_norm.tsum_prod,joint_identity T Δ χ hΔ hDT]

/-- Actual total NEWshort geometry equals its genuine diagonal and both normalized raw signs. -/
lemma geometry_identity (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    (∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p)=
      (∑'p,WeightedShortAFEDiagonalBound.term T Δ χ p)+
      factor false*conj (raw T Δ χ false)+factor true*conj (raw T Δ χ true) := by
  rw [WeightedShortAFEGeometryDecomposition.tsum_identity T Δ hΔ hT χ]
  have hp := identity T Δ χ hΔ (by nlinarith) false
  have hm := identity T Δ χ hΔ (by nlinarith) true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hp hm
  rw [hp,hm]

end DirichletWeylBound.WeightedShortAFEOffDiagonalSeries
