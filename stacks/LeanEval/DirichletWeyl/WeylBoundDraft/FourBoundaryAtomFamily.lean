module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourBoundaryBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryTensorLaws
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOddAtomGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourBoundaryAtomFamily
open Classical Complex CharacterCRT BoundaryFixedScalarExpansion
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

abbrev OddAtom (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m)) :=
  {A : ZMod m×ZMod m→ℂ // FixedAtom (rightFactor (ZMod.chineseRemainder h) χ)
    (rightFactor (ZMod.chineseRemainder h) ψ) A}

abbrev Index (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m)) :=
  Fin 3×OddAtom h χ ψ

/-- The actual distinct three-stratum by odd-atom tensor family. -/
def value (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) : ZMod (4*m)×ZMod (4*m)→ℂ :=
  BoundaryAtomTensor.value h (FourBoundaryBasisCore.row a.1) a.2.val

/-- Its genuine counting mass retains both the four and odd factors. -/
def mass (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) : ℝ :=
  FourBoundaryBasisCore.mass a.1*BoundaryFiniteNorm.squared a.2.val

omit [NeZero m] in
theorem odd (h : (4:ℕ).Coprime m) : Odd m :=
  Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left (show 2∣4 by decide) h)

/-- The odd fixed-character index is genuinely finite; no atom presentation is duplicated. -/
@[instance_reducible]
def oddFintype (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m)) :
    Fintype (OddAtom h χ ψ) :=
  BoundaryFiniteAtoms.fintype (odd h) _ _

/-- Every tensor mass is strictly positive, including m=1. -/
theorem positive (h : (4 : ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) : 0<mass h χ ψ a :=
  mul_pos (FourBoundaryBasis.mass_positive a.1) (BoundaryFiniteAtoms.positive (odd h) _ _ a.2)

/-- The claimed mass is the actual counting squared norm. -/
theorem squared (h : (4 : ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) : BoundaryFiniteNorm.squared (value h χ ψ a)=mass h χ ψ a := by
  rw [value,BoundaryFourTensorNorm.tensor,FourBoundaryBasis.squared,mass]

/-- The exact tensor Gram is diagonal over the full finite family. -/
theorem gram (h : (4 : ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a b : Index h χ ψ) :
    FiniteRowScalarGram.value (fun c d=>value h χ ψ a (c,d))
      (fun c d=>value h χ ψ b (c,d))=if a=b then (mass h χ ψ a:ℂ) else 0 := by
  rcases a with ⟨r,A⟩
  rcases b with ⟨s,B⟩
  change FiniteRowScalarGram.value
    (fun c d=>FourBoundaryBasisCore.row r ((ZMod.chineseRemainder h c).1,(ZMod.chineseRemainder h d).1)*
      A.val ((ZMod.chineseRemainder h c).2,(ZMod.chineseRemainder h d).2))
    (fun c d=>FourBoundaryBasisCore.row s ((ZMod.chineseRemainder h c).1,(ZMod.chineseRemainder h d).1)*
      B.val ((ZMod.chineseRemainder h c).2,(ZMod.chineseRemainder h d).2))=_
  rw [FiniteRowScalarGram.tensor h (fun c d=>FourBoundaryBasisCore.row r (c,d))
    (fun c d=>FourBoundaryBasisCore.row s (c,d)) (fun c d=>A.val (c,d))
    (fun c d=>B.val (c,d)),FourBoundaryBasis.gram,
    AllCuspOddAtomGram.gram _ _ (odd h)]
  by_cases hr : r=s <;> by_cases hA : A=B <;>
    simp only [hr,hA,Prod.mk.injEq,and_self,and_false,false_and,ite_true,ite_false,mul_zero,zero_mul,
      mass,Complex.ofReal_mul]

/-- Different indices really give different functions, from the positive diagonal Gram. -/
theorem injective (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m)) :
    Function.Injective (value h χ ψ) := by
  intro a b he
  by_contra hab
  have hg := gram h χ ψ a b
  rw [ite_eq_right hab,←he,BoundaryFiniteNorm.gram_self,squared] at hg
  exact (Complex.ofReal_ne_zero.mpr (positive h χ ψ a).ne') hg

/-- With the actual principal four-factor, every atom belongs to the original full boundary space. -/
theorem mem (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (hψ : leftFactor (ZMod.chineseRemainder h) ψ=1) (a : Index h χ ψ) :
    value h χ ψ a∈BoundaryRowSpace.space χ ψ := by
  apply BoundaryTensorLaws.mem h χ ψ (FourBoundaryBasisCore.row a.1) a.2.val
  · rw [hψ]
    exact FourBoundaryBasis.mem _ a.1
  · exact (BoundaryCompatibleLaws.fixed_atom (odd h) _ _ a.2.val a.2.property).1

/-- Every nonzero tensor value lies over a genuine primitive finite top-row fiber. -/
theorem primitive (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) (c d : ZMod (4*m)) (hr : value h χ ψ a (c,d)≠0) :
    Nonempty (FiniteTopRows.Row c d) :=
  BoundaryTensorLaws.primitive h _ _ (FourBoundaryBasis.primitive a.1)
    (BoundaryCompatibleLaws.fixed_atom (odd h) _ _ a.2.val a.2.property).2 c d hr

/-- Exact closed mass formula: the genuine four mass times b*phi(m) for the odd channel. -/
theorem mass_formula (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (a : Index h χ ψ) : ∃ b : ℕ,0<b ∧ b∣m ∧
      mass h χ ψ a=FourBoundaryBasisCore.mass a.1*((b:ℝ)*(Nat.totient m:ℝ)) := by
  obtain ⟨b,hb,hd,he⟩ := BoundaryCompatibleNorm.atom_norm (odd h) _ a.2.val a.2.property.1
  exact ⟨b,hb,hd,congrArg (fun x : ℝ=>FourBoundaryBasisCore.mass a.1*x) he⟩

end DirichletWeylBound.FourBoundaryAtomFamily
