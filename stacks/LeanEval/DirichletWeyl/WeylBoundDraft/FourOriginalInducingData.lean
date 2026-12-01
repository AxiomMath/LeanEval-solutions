module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourInducingLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedInducingPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.PureAxisInducing

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FourOriginalInducingData
open Complex CharacterCRT

/-- The four-factor of the actual primitive level-4m character is precisely the
primitive quadratic character, including the m=1 endpoint. -/
theorem four_value {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (z : ZMod 4) :
    (leftFactor (ZMod.chineseRemainder h) χ) z=(ZMod.χ₄ z : ℂ) :=
  FourCharacterData.primitive_value _ (factors_isPrimitive h χ hχ).1 z

/-- The inducing lift has exactly principal four-factor and unchanged odd factor. -/
theorem lift_factors {m : ℕ} (h : (4:ℕ).Coprime m) (μ : DirichletCharacter ℂ m) :
    leftFactor (ZMod.chineseRemainder h) (FourInducingLift.lift μ)=1 ∧
      rightFactor (ZMod.chineseRemainder h) (FourInducingLift.lift μ)=μ := by
  rw [←FourInducingLift.principal_product h μ]
  exact ⟨BoundaryCharacterCRTProduct.leftFactor_character _ _ _,
    BoundaryCharacterCRTProduct.rightFactor_character _ _ _⟩

/-- A genuine original scalar component with principal four-factor is exactly its odd lift. -/
theorem scalar_character {m : ℕ} (h : (4:ℕ).Coprime m) (ψ : DirichletCharacter ℂ (4*m))
    (h4 : leftFactor (ZMod.chineseRemainder h) ψ=1) :
    ψ=FourInducingLift.lift (rightFactor (ZMod.chineseRemainder h) ψ) := by
  conv_lhs => rw [eq_changeLevel_mul h ψ]
  rw [h4,map_one,one_mul]
  rfl

/-- The actual original denominator character is admissible when its genuine odd ratio
comes from the compatible inducing pair; the original q-level character is retained. -/
theorem actual_admissible {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ ψ : DirichletCharacter ℂ (4*m)) (μ ν : DirichletCharacter ℂ m)
    (hp : μ*ν=(rightFactor (ZMod.chineseRemainder h) χ)^2)
    (hl : μ.conductor*ν.conductor∣m) (hμ : μ.Even) (hν : ν.Even)
    (h4 : leftFactor (ZMod.chineseRemainder h) ψ=1)
    (hψ : rightFactor (ZMod.chineseRemainder h) ψ=μ*ν⁻¹) :
    InducingPairData.Admissible χ ψ := by
  rw [scalar_character h ψ h4,hψ]
  exact FourInducingLift.admissible h χ μ ν hp hl hμ hν

/-- The actual mixed odd pair, extended principally at four, is admissible and has
primitive original-level quotient twist. -/
theorem mixed {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (h4 : (4:ℕ).Coprime (a*b)) (χ : DirichletCharacter ℂ (4*(a*b))) (hχ : χ.IsPrimitive) :
    let χm := rightFactor (ZMod.chineseRemainder h4) χ
    let μ := MixedInducingPair.mu h χm
    let ν := MixedInducingPair.nu h χm
    FourInducingLift.lift μ*FourInducingLift.lift ν=χ^2 ∧
      (FourInducingLift.lift μ).conductor*(FourInducingLift.lift ν).conductor∣4*(a*b) ∧
      (FourInducingLift.lift μ).Even ∧ (FourInducingLift.lift ν).Even ∧
      InducingPairData.Admissible χ (FourInducingLift.lift (MixedInducingPair.psi h χm)) ∧
      (χ*(FourInducingLift.lift μ)⁻¹).IsPrimitive := by
  dsimp only
  let χm := rightFactor (ZMod.chineseRemainder h4) χ
  have hp := MixedInducingPair.pair h χm
  have hl := MixedInducingPair.level h χm
  have he := MixedInducingPair.even h χm
  exact ⟨FourInducingLift.pair h4 χ _ _ hp,FourInducingLift.level _ _ hl,
    InducingPairCRT.changeLevel_even _ _ he.1,InducingPairCRT.changeLevel_even _ _ he.2,
    FourInducingLift.admissible h4 χ _ _ hp hl he.1 he.2,
    FourInducingLift.primitive h4 χ hχ _ _ hp hl⟩

/-- The actual pure-axis odd pair includes the empty m=1 factor. Its principal lift
has literally the original primitive character as quotient twist. -/
theorem axis {m : ℕ} [NeZero m] (h4 : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) :
    let χm := rightFactor (ZMod.chineseRemainder h4) χ
    let μ := FourInducingLift.lift (1 : DirichletCharacter ℂ m)
    let ν := FourInducingLift.lift (χm^2)
    μ*ν=χ^2 ∧ μ.conductor*ν.conductor∣4*m ∧ μ.Even ∧ ν.Even ∧
      InducingPairData.Admissible χ (FourInducingLift.lift (AxisTwistCharacters.character χm)) ∧
      χ*μ⁻¹=χ ∧ (χ*μ⁻¹).IsPrimitive := by
  dsimp only
  let χm := rightFactor (ZMod.chineseRemainder h4) χ
  have hp := PureAxisInducing.data χm
  have H := FourInducingLift.admissible h4 χ _ _ hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  rw [←hp.2.1] at H
  have ht : χ*(FourInducingLift.lift (1:DirichletCharacter ℂ m))⁻¹=χ := by
    simp only [FourInducingLift.lift,map_one,inv_one,mul_one]
  exact ⟨FourInducingLift.pair h4 χ _ _ hp.1,FourInducingLift.level _ _ hp.2.2.1,
    InducingPairCRT.changeLevel_even _ _ hp.2.2.2.1,
    InducingPairCRT.changeLevel_even _ _ hp.2.2.2.2,H,ht,ht.symm ▸ hχ⟩

end DirichletWeylBound.FourOriginalInducingData
