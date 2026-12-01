module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fintype.Prod

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.FiniteTopRows
variable {R : Type*} [CommRing R]

/-- All actual determinant-one top rows over a fixed bottom row. -/
def Row (c d : R) := {p : R × R // p.1*d-p.2*c=1}

/-- A primitive bottom row has exactly one affine copy of the coefficient ring as its top-row fiber. -/
def equivalence (a b c d : R) (h : a*d-b*c=1) : R ≃ Row c d where
  toFun t := ⟨(a+t*c,b+t*d),by dsimp; linear_combination h⟩
  invFun p := a*p.val.2-b*p.val.1
  left_inv t := by dsimp; linear_combination t*h
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      linear_combination p.val.1*h-a*p.property
    · dsimp
      linear_combination p.val.2*h-b*p.property

instance rowFintype [Fintype R] [DecidableEq R] (c d : R) : Fintype (Row c d) :=
  inferInstanceAs (Fintype {p : R × R // p.1*d-p.2*c=1})

/-- Summing all top translations traverses the entire determinant-one top-row fiber once. -/
lemma sum_top_rows [Fintype R] [DecidableEq R] {A : Type*} [AddCommMonoid A]
    (a b c d : R) (h : a*d-b*c=1) (F : R → R → A) :
    (∑ t : R,F (a+t*c) (b+t*d))=∑ p : Row c d,F p.val.1 p.val.2 :=
  (equivalence a b c d h).sum_comp (fun p=>F p.val.1 p.val.2)

lemma scalar_isUnit (n c d : R) (p : Row (n*c) (n*d)) : IsUnit n := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨p.val.1*d-p.val.2*c,?_⟩
  linear_combination p.property

/-- A nonunit scalar forces the determinant-one top-row fiber to be empty. -/
lemma row_isEmpty_of_nonunit (n c d : R) (hn : ¬IsUnit n) : IsEmpty (Row (n*c) (n*d)) :=
  ⟨fun p=>hn (scalar_isUnit n c d p)⟩

end DirichletWeylBound.FiniteTopRows
