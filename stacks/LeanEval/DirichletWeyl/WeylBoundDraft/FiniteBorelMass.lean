module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteBorelMass
open Classical Matrix Matrix.SpecialLinearGroup AllCuspFiniteRowKernel
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Every upper determinant-one matrix has a unit in its lower-right entry. -/
def lowerUnit (A : SL(2,ZMod q)) (hA : A 1 0=0) : (ZMod q)ˣ where
  val := A 1 1
  inv := A 0 0
  val_inv := by
    have h := A.property
    rw [Matrix.det_fin_two] at h
    simpa only [hA,mul_zero,zero_mul,sub_zero,mul_comm] using h
  inv_val := by
    have h := A.property
    rw [Matrix.det_fin_two] at h
    simpa only [hA,mul_zero,sub_zero] using h

/-- Exact upper-triangular parametrization, including the zero ring at level one. -/
def upperEquiv : ((ZMod q)ˣ × ZMod q) ≃ {A : SL(2,ZMod q) // A 1 0=0} where
  toFun p := ⟨⟨!![((p.1⁻¹:(ZMod q)ˣ):ZMod q),p.2;0,(p.1:ZMod q)],by
    simp [Matrix.det_fin_two]⟩,rfl⟩
  invFun A := (lowerUnit A.val A.property,A.val 0 1)
  left_inv p := by
    apply Prod.ext
    · apply Units.ext; rfl
    · rfl
  right_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact A.property.symm
    · rfl

omit [NeZero q] in
lemma norm_weight (A : SL(2,ZMod q)) :
    ‖finiteWeight χ A.val‖=if A 1 0=0 then (1:ℝ) else 0 := by
  by_cases hA : A 1 0=0
  · simp only [finiteWeight,ite_eq_left hA,norm_pow]
    change ‖χ⁻¹ (lowerUnit A hA)‖^2=1
    rw [DirichletCharacter.unit_norm_eq_one,one_pow]
  · simp only [finiteWeight,ite_eq_right hA,norm_zero]

/-- There are exactly q phi(q) unit-modulus original finite weights. -/
lemma sum_norm_weight :
    (∑ A : SL(2,ZMod q),‖finiteWeight χ A.val‖)=(q:ℝ)*(Nat.totient q:ℝ) := by
  simp_rw [norm_weight]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,←Fintype.card_subtype]
  rw [←Fintype.card_congr (upperEquiv (q:=q)),Fintype.card_prod,
    ZMod.card_units_eq_totient,ZMod.card,Nat.cast_mul]
  ring

end DirichletWeylBound.FiniteBorelMass
