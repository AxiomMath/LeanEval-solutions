module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicAFEIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.UncutPrimalTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePowerLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedAFERawIndex
open Complex CubicAFEIndex CoupledPoissonWeight UncutPrimalTerms
variable {q : ℕ}

/-- Forget only the proof that the actual d-index is coprime to q. -/
def primal (p : EisensteinAFE.CubicIndex q) : PrimalPositiveLattice.Index :=
  (p.1.val, ![p.2.1,p.2.2.1,p.2.2.2])

lemma primal_injective : Function.Injective (primal (q:=q)) := by
  intro p u h
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst h)
  · apply Prod.ext
    · simpa [primal] using congrArg (fun v : PrimalPositiveLattice.Index => v.2 0) h
    · apply Prod.ext
      · simpa [primal] using congrArg (fun v : PrimalPositiveLattice.Index => v.2 1) h
      · simpa [primal] using congrArg (fun v : PrimalPositiveLattice.Index => v.2 2) h

lemma primal_range (v : PrimalPositiveLattice.Index) :
    v∈Set.range (primal (q:=q)) ↔ v.1.val.Coprime q := by
  constructor
  · rintro ⟨p,rfl⟩
    exact p.1.property
  · intro hv
    refine ⟨(⟨v.1,hv⟩,v.2 0,v.2 1,v.2 2),?_⟩
    apply Prod.ext
    · rfl
    funext i
    fin_cases i <;> rfl

lemma first (p : EisensteinAFE.CubicIndex q) :
    firstVariable q (point (primal p).2)=firstArgument p := rfl

lemma second (p : EisensteinAFE.CubicIndex q) :
    secondVariable q (primal p).1 (point (primal p).2)=secondArgument p := by
  simp [secondVariable,point,primal,secondArgument]

lemma bessel (p : EisensteinAFE.CubicIndex q) (c : ℝ) :
    besselArgument c (point (primal p).2)=4*Real.pi*Real.sqrt ((right p:ℝ)*left p)/c := by
  simp only [besselArgument,point,primal,right,left,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Nat.cast_mul,mul_assoc]

lemma denominator_primal (p : EisensteinAFE.CubicIndex q) :
    denominator p=((primal p).1:ℝ)*Real.sqrt (point (primal p).2 0*point (primal p).2 1*point (primal p).2 2) := by
  simp [denominator,point,primal]

lemma integer_primal (p : EisensteinAFE.CubicIndex q) :
    integerPoint (primal p).2= ![(right p:ℤ),(p.2.2.1:ℤ),(p.2.2.2:ℤ)] := by
  funext i
  fin_cases i <;> rfl

/-- Actual arithmetic/modulus pairs embed without multiplicity in the proven raw five-variable lattice. -/
def joint (u : EisensteinAFE.CubicIndex q×ℕ+) : PositivePowerLattice.Index := (u.2,primal u.1)

lemma joint_injective : Function.Injective (joint (q:=q)) := by
  intro p u h
  exact Prod.ext (primal_injective (congrArg Prod.snd h)) (congrArg Prod.fst h)

lemma joint_range (v : PositivePowerLattice.Index) :
    v∈Set.range (joint (q:=q)) ↔ v.2.1.val.Coprime q := by
  constructor
  · rintro ⟨p,rfl⟩
    exact p.1.1.property
  · intro hv
    obtain ⟨p,hp⟩ := (primal_range v.2).mpr hv
    exact ⟨(p,v.1),Prod.ext rfl hp⟩

lemma tsum_joint {E : Type*} [NormedAddCommGroup E] (f : PositivePowerLattice.Index→E)
    (hf : ∀v,¬v.2.1.val.Coprime q → f v=0) :
    (∑'u : EisensteinAFE.CubicIndex q×ℕ+,f (joint u))=∑'v,f v := by
  apply joint_injective.tsum_eq
  intro v hv
  rw [joint_range]
  by_contra hn
  exact hv (hf v hn)

end DirichletWeylBound.WeightedAFERawIndex
