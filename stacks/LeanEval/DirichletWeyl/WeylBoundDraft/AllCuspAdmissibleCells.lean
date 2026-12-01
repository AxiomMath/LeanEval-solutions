module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveClass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspAdmissibleCells
open Classical Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspDoubleCosets AllCuspDoubleCosetKernel
open AllCuspNormalizedMatrix AllCuspPositiveLift AllCuspCellCode AllCuspFiniteCells AllCuspPositiveClass
open HyperbolicQuotient CuspStabilizer CuspCellCanonical
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Return an integral cusp-coordinate matrix to the genuine level coordinates. -/
def conjugate (i j : SingularCusp χ) (g : SL(2,ℤ)) : SL(2,ℤ) :=
  RationalCuspAtlas.matrix j.val*g*(RationalCuspAtlas.matrix i.val)⁻¹

lemma conjugate_integral (i j : SingularCusp χ) (b : CongruenceSubgroup.Gamma0 q) :
    conjugate χ i j (integralMatrix χ i j b)=b.val := by
  simp only [conjugate,integralMatrix]
  group

lemma integral_conjugate (i j : SingularCusp χ) (g : SL(2,ℤ))
    (hg : conjugate χ i j g ∈ CongruenceSubgroup.Gamma0 q) :
    integralMatrix χ i j ⟨conjugate χ i j g,hg⟩=g := by
  simp only [conjugate,integralMatrix]
  group

/-- The explicit actual level matrix indexed by a unit and the two finite width residues. -/
def codeMatrix (i j : SingularCusp χ) (c : ℕ+)
    (v : (ZMod c)ˣ × ZMod (width χ j) × ZMod (width χ i)) : SL(2,ℤ) :=
  conjugate χ i j (reconstruct (width χ j) (width χ i) v).val

/-- Admissibility is literal Gamma0 membership of the explicit finite-code matrix. -/
def Admissible (i j : SingularCusp χ) (c : ℕ+) :=
  {v : (ZMod c)ˣ × ZMod (width χ j) × ZMod (width χ i) //
    codeMatrix χ i j c v ∈ CongruenceSubgroup.Gamma0 q}

instance admissibleFintype (i j : SingularCusp χ) (c : ℕ+) : Fintype (Admissible χ i j c) :=
  inferInstanceAs (Fintype {v : (ZMod c)ˣ × ZMod (width χ j) × ZMod (width χ i) //
    codeMatrix χ i j c v ∈ CongruenceSubgroup.Gamma0 q})

lemma admissible_iff (i j : SingularCusp χ) (c : ℕ+)
    (v : (ZMod c)ˣ × ZMod (width χ j) × ZMod (width χ i)) :
    codeMatrix χ i j c v ∈ CongruenceSubgroup.Gamma0 q ↔
      ((codeMatrix χ i j c v 1 0:ℤ):ZMod q)=0 := CongruenceSubgroup.Gamma0_mem

lemma reconstruct_mem (i j : SingularCusp χ) {c : ℕ} [NeZero c] (g : KloostermanCosets.Cell c)
    (hg : conjugate χ i j g.val ∈ CongruenceSubgroup.Gamma0 q) :
    conjugate χ i j (reconstruct (width χ j) (width χ i)
      (CuspCellResidues.code (width χ j) (width χ i) g)).val ∈ CongruenceSubgroup.Gamma0 q := by
  obtain ⟨n,m,h⟩ := reconstruct_relation (width χ j) (width χ i) g
  let b : CongruenceSubgroup.Gamma0 q := ⟨conjugate χ i j g.val,hg⟩
  let a := (generator q (RationalCuspAtlas.matrix j.val))^n*b*
    (generator q (RationalCuspAtlas.matrix i.val))^m
  have he : integralMatrix χ i j a=(reconstruct (width χ j) (width χ i)
      (CuspCellResidues.code (width χ j) (width χ i) g)).val := by
    dsimp only [a]
    rw [integralMatrix_translate,show integralMatrix χ i j b=g.val from integral_conjugate χ i j g.val hg]
    exact h
  rw [←he,conjugate_integral]
  exact a.property

lemma fiberCode_mem (i j : SingularCusp χ) (c : ℕ+) (d : Fiber χ i j c) :
    codeMatrix χ i j c (fiberCode χ i j c d) ∈ CongruenceSubgroup.Gamma0 q := by
  rcases d with ⟨d,hd⟩
  subst c
  apply reconstruct_mem
  change conjugate χ i j (integralMatrix χ i j (positiveLift χ i j d)) ∈ _
  rw [conjugate_integral]
  exact (positiveLift χ i j d).property

/-- The actual admissible code attached to the true double class. -/
def toCode (i j : SingularCusp χ) (c : ℕ+) (d : Fiber χ i j c) : Admissible χ i j c :=
  ⟨fiberCode χ i j c d,fiberCode_mem χ i j c d⟩

lemma toCode_injective (i j : SingularCusp χ) (c : ℕ+) : Function.Injective (toCode χ i j c) := by
  intro d e h
  exact fiberCode_injective χ i j c (congrArg Subtype.val h)

/-- Every admissible finite code defines a genuine Gamma0 matrix. -/
def codeLift (i j : SingularCusp χ) (c : ℕ+) (v : Admissible χ i j c) : CongruenceSubgroup.Gamma0 q :=
  ⟨codeMatrix χ i j c v.val,v.property⟩

lemma codeLift_integral (i j : SingularCusp χ) (c : ℕ+) (v : Admissible χ i j c) :
    integralMatrix χ i j (codeLift χ i j c v)=(reconstruct (width χ j) (width χ i) v.val).val :=
  integral_conjugate χ i j _ v.property

lemma codeLift_lower (i j : SingularCusp χ) (c : ℕ+) (v : Admissible χ i j c) :
    integralMatrix χ i j (codeLift χ i j c v) 1 0=(c:ℤ) := by
  rw [codeLift_integral]
  exact (reconstruct (width χ j) (width χ i) v.val).property

lemma codeLift_pos (i j : SingularCusp χ) (c : ℕ+) (v : Admissible χ i j c) :
    0 < integralMatrix χ i j (codeLift χ i j c v) 1 0 := by
  rw [codeLift_lower]
  exact_mod_cast c.property

lemma codeLift_modulus (i j : SingularCusp χ) (c : ℕ+) (v : Admissible χ i j c) :
    modulus χ i j (ofPositive χ i j (codeLift χ i j c v) (codeLift_pos χ i j c v))=c := by
  have h := modulus_ofPositive χ i j (codeLift χ i j c v) (codeLift_pos χ i j c v)
  rw [codeLift_lower] at h
  exact_mod_cast h

/-- Every admissible residue triple produces a true double class in exactly its own c-fiber. -/
def fromCode (i j : SingularCusp χ) (c : ℕ+) (v : Admissible χ i j c) : Fiber χ i j c :=
  ⟨ofPositive χ i j (codeLift χ i j c v) (codeLift_pos χ i j c v),codeLift_modulus χ i j c v⟩

lemma toCode_fromCode (i j : SingularCusp χ) (c : ℕ+) (v : Admissible χ i j c) :
    toCode χ i j c (fromCode χ i j c v)=v := by
  apply Subtype.ext
  change fiberCode χ i j c (fromCode χ i j c v)=v.val
  unfold fromCode
  rw [fiberCode_ofPositive]
  have he : (⟨integralMatrix χ i j (codeLift χ i j c v),codeLift_lower χ i j c v⟩ : KloostermanCosets.Cell c)=
      reconstruct (width χ j) (width χ i) v.val := Subtype.ext (codeLift_integral χ i j c v)
  rw [he,code_reconstruct]

/-- Exact finite parametrization, with no duplicated central or translation factors. -/
def equivalence (i j : SingularCusp χ) (c : ℕ+) : Fiber χ i j c ≃ Admissible χ i j c :=
  {toFun := toCode χ i j c
   invFun := fromCode χ i j c
   left_inv := fun d=>toCode_injective χ i j c (toCode_fromCode χ i j c (toCode χ i j c d))
   right_inv := toCode_fromCode χ i j c}

/-- The abstract double-coset sum is exactly a finite sum of explicit matrix characters. -/
lemma cellSum_eq_codes (i j : SingularCusp χ) (c : ℕ+) :
    cellSum χ i j c=∑ v : Admissible χ i j c,
      (χ⁻¹ ((codeMatrix χ i j c v.val) 1 1 : ZMod q))^2 := by
  have H := (equivalence χ i j c).symm.sum_comp
    (fun d : Fiber χ i j c=>EffectiveNebentypus.character χ (representative χ i j d.val).val)
  change (∑ v : Admissible χ i j c,
    EffectiveNebentypus.character χ (representative χ i j (fromCode χ i j c v).val).val)=cellSum χ i j c at H
  rw [←H]
  apply Finset.sum_congr rfl
  intro v hv
  change EffectiveNebentypus.character χ
    (representative χ i j (ofPositive χ i j (codeLift χ i j c v) (codeLift_pos χ i j c v))).val=_
  rw [character_ofPositive,EffectiveNebentypus.character_projection,KloostermanCosets.nebentypus_apply]
  rfl

end DirichletWeylBound.AllCuspAdmissibleCells
