module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorIsometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedCosets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedVectorComponents
open UpperHalfPlane TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open TernaryThetaRectangularVectorKernel TernaryThetaRamifiedCosets TernaryThetaEuclidean
variable {q : ℕ} [NeZero q]

/-- Actual inclusion of the original conductor residues in the full polar discriminant. -/
def index (N : ℕ) (r : ZMod q) : Residues q N := (((2*q*r.val:ℕ):ZMod (2*q^2)),0,0)

lemma parameter_index (N : ℕ) [NeZero N] (r : ZMod q) :
    realParameter q N (representative q N (index N r))=![(r.val:ℝ),0,0] := by
  have hr : 2*q*r.val<2*q^2 := by
    have H : (2*q)*r.val<(2*q)*q := Nat.mul_lt_mul_of_pos_left r.val_lt
      (Nat.mul_pos (by norm_num : 0<(2:ℕ)) (NeZero.pos q))
    simpa only [pow_two,mul_assoc] using H
  have hv : ((((2*q*r.val:ℕ):ZMod (2*q^2)).cast):ℤ)=(2*q*r.val:ℕ) := by
    rw [ZMod.cast_eq_val,ZMod.val_natCast_of_lt hr]
  rw [realParameter_formula]
  simp only [representative,index,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,ZMod.cast_zero]
  rw [hv]
  push_cast
  ext i
  fin_cases i <;> simp
  have hq : (q:ℝ)≠0 := by exact_mod_cast NeZero.ne q
  field_simp

lemma index_injective (N : ℕ) [NeZero N] : Function.Injective (index (q:=q) N) := by
  intro r s h
  have he := congrArg (fun t=>realParameter q N (representative q N t)) h
  rw [parameter_index,parameter_index] at he
  have h0 := congrFun he 0
  change (r.val:ℝ)=(s.val:ℝ) at h0
  apply ZMod.val_injective
  exact_mod_cast h0

lemma coset_eq_component (N : ℕ) [NeZero N] (r : ZMod q) (z τ : ℍ) :
    coset N r z τ=raw q N (index N r) z τ := by
  unfold coset raw
  apply tsum_congr
  intro w
  rw [term_euclidean,parameter_index]
  rfl

/-- The literal original χ kernel is exactly this finite component combination. -/
lemma raw_components (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaRamifiedOddFinite.raw χ z τ=
      ∑r : ZMod q,χ r*raw q (q*q) (index (q*q) r) z τ := by
  rw [raw_cosets]
  simp_rw [coset_eq_component]

lemma normalized_components (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaRamifiedOddFinite.normalized χ z τ=
      ∑r : ZMod q,χ r*normalized q (q*q) (index (q*q) r) z τ := by
  rw [TernaryThetaRamifiedOddFinite.normalized,raw_components,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [normalized]
  ring

end DirichletWeylBound.TernaryThetaRamifiedVectorComponents
