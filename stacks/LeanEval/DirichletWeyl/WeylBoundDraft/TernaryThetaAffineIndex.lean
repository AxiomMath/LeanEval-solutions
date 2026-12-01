module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedVectorComponents
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSelectedDilation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineThetaFinite

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineIndex
open UpperHalfPlane Matrix TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularVectorKernel TernaryThetaRectangularCosetArithmetic
open TernaryThetaSelectedDilation TernaryGaussianLattice TernaryThetaLattice

/-- Actual first-coordinate coset1 in the full refined rectangular discriminant. -/
def residueIndex (N : ℕ) : Residues (width N) (period N) :=
  TernaryThetaRamifiedVectorComponents.index (period N) (1:ZMod (width N))

lemma one_val (N : ℕ) [NeZero N] : (1:ZMod (width N)).val=1 := by
  have h : 1<width N := by
    have hN := NeZero.pos N
    dsimp [width]
    omega
  simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt h)

lemma parameter_index (N : ℕ) [NeZero N] :
    realParameter (width N) (period N) (representative (width N) (period N) (residueIndex N))=![1,0,0] := by
  rw [residueIndex,TernaryThetaRamifiedVectorComponents.parameter_index,one_val,Nat.cast_one]

lemma point_formula (N : ℕ) [NeZero N] (w : Fin 3→ℤ) :
    point (width N) (period N) (residueIndex N) w=
      ![1+(width N:ℝ)*(w 0:ℝ),(w 1:ℝ),(period N:ℝ)*(w 2:ℝ)] := by
  rw [point_eq_shift,parameter_index]
  funext i
  fin_cases i <;> simp

lemma coordinate_real (N : ℕ) [NeZero N] (w : Fin 3→ℤ) :
    real (coordinateEquiv N w).val.val=
      dilateVector (point (width N) (period N) (residueIndex N) w) := by
  rw [coordinateEquiv_val,point_formula]
  funext i
  fin_cases i <;> simp [real,dilateVector,width,period]
  ring

/-- Remove exactly the affine selector's zero terms; its finite character is literally one on support. -/
lemma tsum_selected {q : ℕ} (χ : DirichletCharacter ℂ q) (f : Lattice (q*q)→ℂ) :
    (∑'v : Lattice (q*q),AffineThetaFinite.finite χ v*f v)=
      ∑'v : Selected (q*q),f v.val := by
  classical
  have hs : Function.support (fun v : Lattice (q*q)=>AffineThetaFinite.finite χ v*f v) ⊆
      {v | AffineSplitSelector.selected (q*q) v.val} := by
    intro v hv
    by_contra h
    change ¬AffineSplitSelector.selected (q*q) v.val at h
    exact hv (by simp [AffineThetaFinite.finite_eq,h])
  rw [←tsum_subtype_eq_of_support_subset hs]
  apply tsum_congr
  intro v
  have hv : AffineSplitSelector.selected (q*q) v.val.val := v.property
  simp only [AffineThetaFinite.finite_eq,ite_eq_left hv,one_mul]

end DirichletWeylBound.TernaryThetaAffineIndex
