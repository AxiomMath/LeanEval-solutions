module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFEGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedAFEKloostermanConjugation
open Complex KloostermanPoisson CompleteCharacterSum CubicAFEIndex
open scoped ComplexConjugate

/-- The squared character is even on units, so simultaneous argument reflection is exact. -/
lemma simultaneous_neg {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (a b : ZMod (q*r)) : twistedKloosterman χ (-a) (-b)=twistedKloosterman χ a b := by
  unfold twistedKloosterman
  apply Fintype.sum_equiv (Equiv.neg (ZMod (q*r))ˣ)
  intro y
  have he : χ (-1 : ZMod q)^2=1 := by
    rw [←map_pow]
    norm_num
  simp only [Equiv.neg_apply,Units.val_neg,inv_neg,Units.val_neg,map_neg]
  have hn (z : ZMod q) : χ (-z)^2=χ z^2 := by
    rw [show -z=(-1)*z by ring,map_mul,mul_pow,he,one_mul]
  rw [hn]
  congr 2
  ring

lemma switch_neg {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (a b : ZMod (q*r)) : twistedKloosterman χ a (-b)=twistedKloosterman χ (-a) b := by
  simpa only [neg_neg] using simultaneous_neg χ (-a) b

/-- The actual Gram coefficient is the conjugate of the raw PLUS coefficient. -/
lemma plus {q : ℕ} (χ : DirichletCharacter ℂ q) [NeZero q]
    (p : EisensteinAFE.CubicIndex q) (r : ℕ+) :
    WeightedAFEGeometry.twist χ p*PoincareGram.gramCoefficient χ (right p:ℤ) (left p:ℤ) r=
      conj (weightPlus (r:=r.val) χ (frequencyVector ![(right p:ℤ),(p.2.2.1:ℤ),(p.2.2.2:ℤ)])) := by
  simp [WeightedAFEGeometry.twist,PoincareGram.gramCoefficient,weightPlus,frequencyVector,
    left,mul_comm,mul_left_comm]

/-- MINUS keeps the same outer character factor and moves the sign across the Kloosterman arguments. -/
lemma minus {q : ℕ} (χ : DirichletCharacter ℂ q) [NeZero q]
    (p : EisensteinAFE.CubicIndex q) (r : ℕ+) :
    WeightedAFEGeometry.twist χ p*PoincareGram.gramCoefficient χ (right p:ℤ) (-(left p:ℤ)) r=
      conj (weightMinus (r:=r.val) χ (frequencyVector ![(right p:ℤ),(p.2.2.1:ℤ),(p.2.2.2:ℤ)])) := by
  simp only [WeightedAFEGeometry.twist,PoincareGram.gramCoefficient,Int.cast_neg]
  rw [switch_neg]
  simp [weightMinus,frequencyVector,left,mul_comm,mul_left_comm]

end DirichletWeylBound.WeightedAFEKloostermanConjugation
