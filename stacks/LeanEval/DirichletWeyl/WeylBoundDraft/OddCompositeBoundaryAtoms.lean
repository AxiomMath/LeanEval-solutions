module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompositeBoundaryAtomRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.Arithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFixedScalarExpansion
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedAtomScalar
public import LeanEval.DirichletWeyl.WeylBoundDraft.PureAxisInducing
public import Mathlib.Data.Nat.Factorization.Induction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OddCompositeBoundaryAtoms
open Complex CharacterCRT CompositeBoundaryAtomRows BoundaryAtomData

/-- Genuine inductive atoms at every odd cube-free primitive level, including level one. -/
theorem both : ∀ q : ℕ,q.IsCubeFree' → Odd q → ∀ [NeZero q]
    (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      Atom q χ (axisRow χ) ∧ Atom q χ (transverseRow χ) := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p k hp hk hq ho
    have hk3 : k<3 := by
      apply Nat.lt_of_not_ge
      intro H
      exact hq.prime_cube_not_dvd hp (pow_dvd_pow p H)
    have hk12 : k=1 ∨ k=2 := by omega
    rcases hk12 with rfl | rfl
    · rw [pow_one]
      intro _ χ _
      refine ⟨Atom.prime_axis hp χ,?_⟩
      rw [transverse_original hp.one_lt]
      exact Atom.prime_transverse hp χ
    · intro _ χ hχ
      have hp2 : p≠2 := by intro hh;subst p;obtain ⟨r,hr⟩ := ho;omega
      refine ⟨Atom.prime_square_axis hp hp2 χ hχ,?_⟩
      have hp_sq : 1<p^2 := by nlinarith [hp.one_lt]
      rw [transverse_original hp_sq]
      exact Atom.prime_square_transverse hp hp2 χ hχ
  · intro hq
    exact (hq.ne_zero rfl).elim
  · intro _ _ _ χ _
    rw [axis_one,transverse_one]
    exact ⟨Atom.one χ,Atom.one χ⟩
  · intro a b ha hb hab hinda hindb hq ho _ χ hχ
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    obtain ⟨hχa,hχb⟩ := factors_isPrimitive hab χ hχ
    have hA := hinda (hq.of_dvd (a.dvd_mul_right b)) (Nat.odd_mul.mp ho).1 _ hχa
    have hB := hindb (hq.of_dvd (b.dvd_mul_left a)) (Nat.odd_mul.mp ho).2 _ hχb
    constructor
    · rw [←axis_tensor hab χ]
      exact Atom.tensor hab χ hA.1 hB.1
    · rw [←transverse_tensor hab χ]
      exact Atom.tensor hab χ hA.2 hB.2

lemma axis_atom {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (ho : Odd q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) : Atom q χ (axisRow χ) :=
  (both q hq ho χ hχ).1

lemma transverse_atom {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (ho : Odd q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) : Atom q χ (transverseRow χ) :=
  (both q hq ho χ hχ).2

lemma transverse_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    BoundaryScalarProjection.HasCharacter (χ^2) (transverseRow χ) := by
  unfold BoundaryScalarProjection.HasCharacter
  intro u c d
  exact map_mul (χ^2) (u:ZMod q) c

lemma transverse_admissible {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    InducingPairData.Admissible χ (χ^2) := by
  refine ⟨χ^2,1,by simp,by simp,?_,InducingPairData.square_even χ,InducingPairData.one_even q⟩
  simpa only [DirichletCharacter.conductor_one,mul_one] using (χ^2).conductor_dvd_level

lemma axis_fixed {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (ho : Odd q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    BoundaryFixedScalarExpansion.FixedAtom χ ((χ⁻¹)^2) (axisRow χ) :=
  ⟨axis_atom hq ho χ hχ,PureAxisInducing.hasCharacter χ,PureAxisInducing.admissible χ⟩

lemma transverse_fixed {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (ho : Odd q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    BoundaryFixedScalarExpansion.FixedAtom χ (χ^2) (transverseRow χ) :=
  ⟨transverse_atom hq ho χ hχ,transverse_character χ,transverse_admissible χ⟩

/-- The genuine mixed atom uses the canonical level-one transverse factor. -/
def mixedRow {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    ZMod (a*b)×ZMod (a*b)→ℂ :=
  BoundaryAtomTensor.value h (axisRow (leftFactor (ZMod.chineseRemainder h) χ))
    (transverseRow (rightFactor (ZMod.chineseRemainder h) χ))

lemma mixed_atom {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (hq : (a*b).IsCubeFree') (ho : Odd (a*b)) (χ : DirichletCharacter ℂ (a*b))
    (hχ : χ.IsPrimitive) : Atom (a*b) χ (mixedRow h χ) := by
  obtain ⟨hχa,hχb⟩ := factors_isPrimitive h χ hχ
  exact Atom.tensor h χ
    (axis_atom (hq.of_dvd (a.dvd_mul_right b)) (Nat.odd_mul.mp ho).1 _ hχa)
    (transverse_atom (hq.of_dvd (b.dvd_mul_left a)) (Nat.odd_mul.mp ho).2 _ hχb)

lemma mixed_character {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) :
    BoundaryScalarProjection.HasCharacter (MixedInducingPair.psi h χ) (mixedRow h χ) := by
  rw [←MixedAtomScalar.character_eq h χ]
  exact BoundaryCharacterCRTProduct.tensor_character _ _ _ _ _
    (BoundaryAtomScalarLocal.axis_character _)
    (by simpa only [MixedInducingPair.transverseCharacter,inv_pow,inv_inv] using
      transverse_character (rightFactor (ZMod.chineseRemainder h) χ))

lemma mixed_fixed {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (hq : (a*b).IsCubeFree') (ho : Odd (a*b)) (χ : DirichletCharacter ℂ (a*b))
    (hχ : χ.IsPrimitive) :
    BoundaryFixedScalarExpansion.FixedAtom χ (MixedInducingPair.psi h χ) (mixedRow h χ) :=
  ⟨mixed_atom h hq ho χ hχ,mixed_character h χ,MixedInducingPair.admissible h χ⟩

lemma mixed_original {a b : ℕ} (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) :
    mixedRow h χ=(fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) := by
  rw [mixedRow,transverse_original hb]
  rfl

end DirichletWeylBound.OddCompositeBoundaryAtoms
