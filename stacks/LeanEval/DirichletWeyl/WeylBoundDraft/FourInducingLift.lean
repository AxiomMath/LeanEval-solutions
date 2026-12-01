module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourCharacterData
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCharacterCRTProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingCharacterPair

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourInducingLift
open Complex CharacterCRT BoundaryCharacterCRTProduct
variable {m : ℕ}

/-- Principal extension at four of a genuine odd-level inducing character. -/
def lift (μ : DirichletCharacter ℂ m) : DirichletCharacter ℂ (4*m) :=
  μ.changeLevel (m.dvd_mul_left 4)

/-- The CRT product is the product of the actual raised characters. -/
theorem product_eq (h : (4:ℕ).Coprime m) (κ : DirichletCharacter ℂ 4)
    (θ : DirichletCharacter ℂ m) :
    character (ZMod.chineseRemainder h) κ θ =
      κ.changeLevel (Nat.dvd_mul_right 4 m) * lift θ := by
  simpa only [leftFactor_character,rightFactor_character,lift] using
    eq_changeLevel_mul h (character (ZMod.chineseRemainder h) κ θ)

/-- The lift has the principal four-factor even at nonunit residues. -/
theorem principal_product (h : (4:ℕ).Coprime m) (μ : DirichletCharacter ℂ m) :
    character (ZMod.chineseRemainder h) 1 μ=lift μ := by
  rw [product_eq,map_one,one_mul]

/-- The odd pair product lifts to the square of the original level-4m character. -/
theorem pair (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (μ ν : DirichletCharacter ℂ m)
    (hp : μ*ν=(rightFactor (ZMod.chineseRemainder h) χ)^2) :
    lift μ*lift ν=χ^2 := by
  unfold lift
  rw [←map_mul,hp]
  conv_rhs => rw [eq_changeLevel_mul h χ]
  rw [mul_pow,←map_pow,FourCharacterData.square,map_one,one_mul,map_pow]

/-- The lifted scalar character is exactly the lifted odd ratio. -/
theorem ratio (μ ν : DirichletCharacter ℂ m) : lift (μ*ν⁻¹)=lift μ*(lift ν)⁻¹ := by
  simp only [lift,map_mul,map_inv]

/-- The primitive twist retains the original modulus-four character. -/
theorem twist (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (μ : DirichletCharacter ℂ m) :
    χ*(lift μ)⁻¹=character (ZMod.chineseRemainder h)
      (leftFactor (ZMod.chineseRemainder h) χ)
      (rightFactor (ZMod.chineseRemainder h) χ*μ⁻¹) := by
  rw [product_eq]
  conv_lhs => rw [eq_changeLevel_mul h χ]
  simp only [lift,map_mul,map_inv]
  ac_rfl

/-- Both inducing conductors still fit the original level. -/
theorem level [NeZero m] (μ ν : DirichletCharacter ℂ m)
    (hl : μ.conductor*ν.conductor∣m) : (lift μ).conductor*(lift ν).conductor∣4*m := by
  simp only [lift,DirichletCharacter.conductor_changeLevel]
  exact hl.trans (m.dvd_mul_left 4)

/-- Lifting preserves the exact even inducing pair and scalar ratio. -/
theorem admissible [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (μ ν : DirichletCharacter ℂ m)
    (hp : μ*ν=(rightFactor (ZMod.chineseRemainder h) χ)^2)
    (hl : μ.conductor*ν.conductor∣m) (hμ : μ.Even) (hν : ν.Even) :
    InducingPairData.Admissible χ (lift (μ*ν⁻¹)) :=
  ⟨lift μ,lift ν,pair h χ μ ν hp,ratio μ ν,level μ ν hl,
    InducingPairCRT.changeLevel_even _ μ hμ,InducingPairCRT.changeLevel_even _ ν hν⟩

/-- Primitivity of the actual inverse-pair twist follows at the original level. -/
theorem primitive [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (μ ν : DirichletCharacter ℂ m)
    (hp : μ*ν=(rightFactor (ZMod.chineseRemainder h) χ)^2)
    (hl : μ.conductor*ν.conductor∣m) : (χ*(lift μ)⁻¹).IsPrimitive :=
  InducingCharacterPair.twist_isPrimitive χ _ _ hχ (pair h χ μ ν hp) (level μ ν hl)

end DirichletWeylBound.FourInducingLift
