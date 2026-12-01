module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowParity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFiniteRowParity
open Classical Complex Matrix AllCuspLogPackets AllCuspFiniteRowKernel
open FiniteTopRows
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
lemma finiteWeight_neg (A : Matrix (Fin 2) (Fin 2) (ZMod q)) :
    finiteWeight χ (-A)=finiteWeight χ A := by
  simp only [finiteWeight,Matrix.neg_apply,neg_eq_zero]
  congr 1
  rw [←map_pow,neg_sq,map_pow]

/-- Literal sign change of both top and bottom rows preserves the determinant-one fiber. -/
def negRow (c d : ZMod q) : Row c d ≃ Row (-c) (-d) where
  toFun p := ⟨(-p.val.1,-p.val.2),by simpa only [neg_mul_neg] using p.property⟩
  invFun p := ⟨(-p.val.1,-p.val.2),by
    have h := p.property
    simp only [mul_neg] at h
    simpa only [neg_mul] using h⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

lemma row_even (i j : SingularCusp χ) (c d : ZMod q) :
    rowKernel χ i j (-c) (-d)=rowKernel χ i j c d := by
  unfold rowKernel
  rw [←Equiv.sum_comp (negRow c d)]
  apply Finset.sum_congr rfl
  intro p _
  change finiteWeight χ (conjugateFinite χ i j !![-p.val.1,-p.val.2;-c,-d])=_
  have he : (!![-p.val.1,-p.val.2;-c,-d] : Matrix (Fin 2) (Fin 2) (ZMod q))=
      - !![p.val.1,p.val.2;c,d] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [he,conjugateFinite,Matrix.mul_neg,Matrix.neg_mul,finiteWeight_neg]
  rfl

lemma mass_even (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    Function.Even (PeriodicRowLFunction.mass ⟨q,NeZero.pos q⟩
      (FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ)) :=
  FiniteRowParity.projected_mass_even ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) (row_even χ i j) ψ

end DirichletWeylBound.AllCuspFiniteRowParity
