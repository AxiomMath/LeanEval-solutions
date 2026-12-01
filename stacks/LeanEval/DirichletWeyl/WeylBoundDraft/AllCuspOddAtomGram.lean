module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFiniteAtoms
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleLaws
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspAtomFrame
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFixedScalarDivisor

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspOddAtomGram
open Classical Complex BoundaryFixedScalarExpansion AllCuspLogPackets
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)

/-- Exact diagonal counting Gram for all distinct genuine fixed-character odd atoms. -/
theorem gram (ho : Odd q)
    (A B : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}) :
    FiniteRowScalarGram.value (fun c d=>A.val (c,d)) (fun c d=>B.val (c,d))=
      if A=B then (BoundaryFiniteNorm.squared A.val:ℂ) else 0 := by
  by_cases h : A=B
  · subst B
    rw [ite_eq_left rfl,BoundaryFiniteNorm.gram_self]
  · rw [ite_eq_right h]
    have hh := BoundaryCompatibleOrthogonality.atom_gram_zero ho χ B.val A.val
      B.property.1 A.property.1 (fun he=>h (Subtype.ext he.symm))
    simpa only [FiniteRowScalarGram.value,Fintype.sum_prod_type,mul_comm] using hh

/-- Literal original cusp rows expand in the exhaustive finite family of distinct atoms. -/
theorem expansion (hq : q.IsCubeFree') (hχ : χ.IsPrimitive)
    [Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}] :
    ∃ p : SingularCusp χ→{A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}→ℂ,
      ∀ j x,AllCuspResidueGram.row χ j ψ x=∑ A,p j A*A.val x := by
  have he (j : SingularCusp χ) :
      ∃ p : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}→ℂ,
        ∀ x,AllCuspResidueGram.row χ j ψ x=∑ A,p A*A.val x := by
    obtain ⟨C,hC,_⟩ := AllCuspFixedScalarDivisor.finite_sum hq χ hχ j ψ
    refine ⟨C,?_⟩
    intro x
    rw [Finsupp.sum_fintype C _ (by intro A; simp only [zero_smul])] at hC
    have hh := congrFun hC x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,AllCuspResidueGram.row] using hh.symm
  choose p hp using he
  exact ⟨p,hp⟩

/-- Unconditional finite diagonalization of the ORIGINAL same-scalar cusp Gram at odd
primitive cube-free level, with exact q²φ(q)/atom-mass weights and all genuine atoms. -/
theorem matrix (hq : q.IsCubeFree') (ho : Odd q) (hχ : χ.IsPrimitive)
    [Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}] (x y : ZMod q×ZMod q) :
    AllCuspResidueGram.matrix χ ψ ψ x y=
      ∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
        ((q:ℂ)^2*(Nat.totient q:ℂ)/(BoundaryFiniteNorm.squared A.val:ℂ))*
          A.val x*conj (A.val y) := by
  let α := {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}
  obtain ⟨p,hp⟩ := expansion χ ψ hq hχ
  have hA (A : α) : A.val∈BoundaryRowSpace.space χ ψ :=
    (BoundaryCompatibleLaws.fixed_atom ho χ ψ A.val A.property).1
  have hprim (A : α) (cd : ZMod q×ZMod q)
      (hn : ¬Nonempty (FiniteTopRows.Row cd.1 cd.2)) : A.val cd=0 := by
    by_contra hz
    exact hn ((BoundaryCompatibleLaws.fixed_atom ho χ ψ A.val A.property).2 cd.1 cd.2 hz)
  have hg (A B : α) :
      FiniteRowScalarGram.value (fun c d=>A.val (c,d)) (fun c d=>B.val (c,d))=
        @ite ℂ (A=B) (Classical.propDecidable (A=B))
          (BoundaryFiniteNorm.squared A.val:ℂ) 0 := by
    by_cases he : A=B
    · subst B
      rw [ite_eq_left rfl]
      exact BoundaryFiniteNorm.gram_self A.val
    · rw [ite_eq_right he]
      simpa only [he,ite_false] using gram χ ψ ho A B
  exact AllCuspAtomFrame.matrix_eq χ ψ (fun A : α=>A.val)
    (fun A : α=>BoundaryFiniteNorm.squared A.val)
    (fun A=>(BoundaryFiniteAtoms.positive ho χ ψ A).ne') hg hA hprim p hp x y

end DirichletWeylBound.AllCuspOddAtomGram
