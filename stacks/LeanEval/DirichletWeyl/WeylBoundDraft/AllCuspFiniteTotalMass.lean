module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowTotalMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFiniteTotalMass
open Classical Matrix Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspFiniteRowKernel
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Exact parametrization of every finite determinant-one matrix by its two bottom entries and top row. -/
def rowsEquiv : (Σ c : ZMod q,Σ d : ZMod q,FiniteTopRows.Row c d) ≃ SL(2,ZMod q) where
  toFun p := ⟨!![p.2.2.val.1,p.2.2.val.2;p.1,p.2.1],by
    rw [Matrix.det_fin_two]
    exact p.2.2.property⟩
  invFun A := ⟨A 1 0,A 1 1,⟨(A 0 0,A 0 1),by
    simpa only [Matrix.det_fin_two] using A.property⟩⟩
  left_inv p := by rfl
  right_inv A := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

lemma sum_rows (F : Matrix (Fin 2) (Fin 2) (ZMod q)→ℂ) :
    (∑ c,∑ d,∑ p : FiniteTopRows.Row c d,F !![p.val.1,p.val.2;c,d])=
      ∑ A : SL(2,ZMod q),F A.val := by
  have he := Equiv.sum_comp (rowsEquiv (q:=q)) (fun A=>F A.val)
  change (∑ p : (Σ c : ZMod q,Σ d : ZMod q,FiniteTopRows.Row c d),
    F !![p.2.2.val.1,p.2.2.val.2;p.1,p.2.1])=_ at he
  simpa only [Fintype.sum_sigma] using he

/-- The actual two cusp conjugations merely permute the entire finite special linear group. -/
lemma total_row_eq (i j : SingularCusp χ) :
    (∑ c,∑ d,rowKernel χ i j c d)=∑ A : SL(2,ZMod q),finiteWeight χ A.val := by
  simp only [rowKernel]
  apply (sum_rows (fun A=>finiteWeight χ (conjugateFinite χ i j A))).trans
  let L := reduce q (RationalCuspAtlas.matrix j.val)
  let R := reduce q (RationalCuspAtlas.matrix i.val)⁻¹
  change (∑ A : SL(2,ZMod q),finiteWeight χ (L*A*R).val)=_
  exact (Equiv.sum_comp (Equiv.mulLeft L) (fun A : SL(2,ZMod q)=>finiteWeight χ (A*R).val)).trans
    (Equiv.sum_comp (Equiv.mulRight R) (fun A : SL(2,ZMod q)=>finiteWeight χ A.val))

/-- A genuine diagonal unit in the finite determinant-one group. -/
def diagonalUnit (u : (ZMod q)ˣ) : SL(2,ZMod q) :=
  ⟨!![(u⁻¹: (ZMod q)ˣ),0;0,(u:ZMod q)],by simp [Matrix.det_fin_two]⟩

omit [NeZero q] in
lemma weight_diagonal (u : (ZMod q)ˣ) (A : SL(2,ZMod q)) :
    finiteWeight χ (diagonalUnit u*A).val=(χ⁻¹ (u:ZMod q))^2*finiteWeight χ A.val := by
  have h0 : (diagonalUnit u*A) 1 0=(u:ZMod q)*A 1 0 := by
    change (!![((u⁻¹:(ZMod q)ˣ):ZMod q),0;0,(u:ZMod q)]*A.val) 1 0=_
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  have h1 : (diagonalUnit u*A) 1 1=(u:ZMod q)*A 1 1 := by
    change (!![((u⁻¹:(ZMod q)ˣ):ZMod q),0;0,(u:ZMod q)]*A.val) 1 1=_
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  simp only [finiteWeight,h0,h1]
  simp only [u.mul_right_eq_zero]
  split_ifs <;> simp only [map_mul,mul_pow,mul_zero]

lemma total_weight_zero (hχ : χ^2≠1) : (∑ A : SL(2,ZMod q),finiteWeight χ A.val)=0 := by
  have hχinv : (χ⁻¹)^2≠1 := by
    intro hh
    apply hχ
    have he := congrArg (fun ψ : DirichletCharacter ℂ q=>ψ⁻¹) hh
    simpa using he
  obtain ⟨u,hu⟩ := MulChar.ne_one_iff.mp hχinv
  rw [MulChar.pow_apply_coe] at hu
  have he := Equiv.sum_comp (Equiv.mulLeft (diagonalUnit u)) (fun A : SL(2,ZMod q)=>finiteWeight χ A.val)
  change (∑ A : SL(2,ZMod q),finiteWeight χ (diagonalUnit u*A).val)=_ at he
  simp only [weight_diagonal,←Finset.mul_sum] at he
  by_contra hn
  exact hu ((mul_eq_right₀ hn).mp he)

lemma total_row_zero (hχ : χ^2≠1) (i j : SingularCusp χ) :
    (∑ c,∑ d,rowKernel χ i j c d)=0 := by
  rw [total_row_eq,total_weight_zero χ hχ]

end DirichletWeylBound.AllCuspFiniteTotalMass
