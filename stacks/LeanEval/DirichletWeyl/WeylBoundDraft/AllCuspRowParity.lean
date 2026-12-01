module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowCharacterProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicRowLFunction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspRowParity
open Classical Matrix AllCuspLogPackets AllCuspFiniteRowKernel FiniteTopRows
open FiniteRowCharacterProjection PeriodicRowLFunction
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
lemma finiteWeight_neg (A : Matrix (Fin 2) (Fin 2) (ZMod q)) : finiteWeight χ (-A)=finiteWeight χ A := by
  simp only [finiteWeight,Matrix.neg_apply,neg_eq_zero,←map_pow,neg_sq]

lemma conjugateFinite_neg (i j : SingularCusp χ) (A : Matrix (Fin 2) (Fin 2) (ZMod q)) :
    conjugateFinite χ i j (-A)= -conjugateFinite χ i j A := by
  simp only [conjugateFinite,mul_neg,neg_mul]

/-- Negating all four entries preserves the determinant-one top-row fiber. -/
def negRows {R : Type*} [CommRing R] (c d : R) : Row c d ≃ Row (-c) (-d) where
  toFun p := ⟨(-p.val.1,-p.val.2),by simpa only [neg_mul_neg] using p.property⟩
  invFun p := ⟨(-p.val.1,-p.val.2),by
    have hp := p.property
    dsimp at hp ⊢
    linear_combination hp⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

/-- The actual squared nebentypus makes the finite cusp row kernel simultaneously even. -/
lemma rowKernel_neg (i j : SingularCusp χ) (c d : ZMod q) :
    rowKernel χ i j (-c) (-d)=rowKernel χ i j c d := by
  unfold rowKernel
  rw [←(negRows c d).sum_comp]
  apply Finset.sum_congr rfl
  intro p hp
  have he : !![-p.val.1,-p.val.2;-c,-d]= -(!![p.val.1,p.val.2;c,d]) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  change finiteWeight χ (conjugateFinite χ i j !![-p.val.1,-p.val.2;-c,-d])=_
  rw [he,conjugateFinite_neg,finiteWeight_neg]

lemma project_neg_of (n : ℕ+) (K : ZMod n → ZMod n → ℂ)
    (hK : ∀ c d,K (-c) (-d)=K c d) (ψ : DirichletCharacter ℂ n) (c d : ZMod n) :
    project n K ψ (-c) (-d)=project n K ψ c d := by
  unfold project
  simp only [mul_neg,hK]

lemma project_neg (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (c d : ZMod q) :
    project (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) ψ (-c) (-d)=
      project (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) ψ c d :=
  project_neg_of (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) (rowKernel_neg χ i j) ψ c d

/-- The actual periodic numerator of every character projection is even. -/
lemma mass_even (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    Function.Even (mass (⟨q,NeZero.pos q⟩:ℕ+) (project (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) ψ)) := by
  intro c
  unfold mass
  calc
    _ = ∑ d : ZMod q, project (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) ψ (-c) (-d) :=
      (Equiv.sum_comp (Equiv.neg (ZMod q)) _).symm
    _ = _ := by apply Finset.sum_congr rfl; intro d hd; exact project_neg χ i j ψ c d

end DirichletWeylBound.AllCuspRowParity
