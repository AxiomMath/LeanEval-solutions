module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingPairCRT
public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingCharacterPair

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MixedInducingPair
open Complex CharacterCRT

/-- The actual inverse-square character on the axis factor. -/
def axisCharacter {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :=
  (leftFactor (ZMod.chineseRemainder h) χ)⁻¹ ^ 2

/-- The actual inverse-square character on the transverse factor. -/
def transverseCharacter {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :=
  (rightFactor (ZMod.chineseRemainder h) χ)⁻¹ ^ 2

/-- The first inducing character carries the transverse square. -/
def mu {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :=
  (rightFactor (ZMod.chineseRemainder h) χ ^ 2).changeLevel (b.dvd_mul_left a)

/-- The second inducing character carries the axis square. -/
def nu {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :=
  (leftFactor (ZMod.chineseRemainder h) χ ^ 2).changeLevel (a.dvd_mul_right b)

/-- The inducing product is the square of the literal global character. -/
theorem pair {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    mu h χ * nu h χ = χ^2 := by
  have H := congrArg (fun X : DirichletCharacter ℂ (a*b) => X^2) (eq_changeLevel_mul h χ)
  simpa only [mu,nu,mul_pow,map_pow,mul_comm] using H.symm

/-- Both genuine inducing characters are even. -/
theorem even {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    (mu h χ).Even ∧ (nu h χ).Even :=
  ⟨InducingPairCRT.changeLevel_even _ _ (InducingPairData.square_even _),
    InducingPairCRT.changeLevel_even _ _ (InducingPairData.square_even _)⟩

/-- The actual conductor product fits the original level. -/
theorem level {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) : (mu h χ).conductor * (nu h χ).conductor ∣ a*b := by
  simp only [mu,nu,DirichletCharacter.conductor_changeLevel]
  rw [mul_comm a b]
  exact Nat.mul_dvd_mul (DirichletCharacter.conductor_dvd_level _)
    (DirichletCharacter.conductor_dvd_level _)

/-- The resulting inverse-pair twist is primitive whenever the original character is primitive. -/
theorem primitive {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (hχ : χ.IsPrimitive) :
    (χ*(mu h χ)⁻¹).IsPrimitive :=
  InducingCharacterPair.twist_isPrimitive χ _ _ hχ (pair h χ) (level h χ)

/-- The axis character's inverse, raised to the original level, is the second inducing character. -/
theorem axis_inverse {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    (axisCharacter h χ)⁻¹.changeLevel (a.dvd_mul_right b) = nu h χ := by
  simp only [axisCharacter,nu,inv_pow,inv_inv]

/-- The transverse character's inverse, raised to the original level, is the first inducing character. -/
theorem transverse_inverse {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    (transverseCharacter h χ)⁻¹.changeLevel (b.dvd_mul_left a) = mu h χ := by
  simp only [transverseCharacter,mu,inv_pow,inv_inv]

/-- Distributing the inverse original character gives precisely the first primitive twist. -/
theorem quotient_twist {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    χ⁻¹*(axisCharacter h χ)⁻¹.changeLevel (a.dvd_mul_right b) = χ*(mu h χ)⁻¹ := by
  rw [axis_inverse]
  have H := pair h χ
  calc
    _ = χ⁻¹*((mu h χ * nu h χ)*(mu h χ)⁻¹) := by simp [mul_left_comm,mul_comm]
    _ = χ*(mu h χ)⁻¹ := by rw [H]; group

/-- The divisor character is the inverse member of the same inducing pair. -/
theorem divisor_twist {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    χ⁻¹*(transverseCharacter h χ)⁻¹.changeLevel (b.dvd_mul_left a) = χ*(nu h χ)⁻¹ := by
  rw [transverse_inverse]
  have H := pair h χ
  calc
    _ = χ⁻¹*((mu h χ * nu h χ)*(nu h χ)⁻¹) := by simp [mul_assoc,mul_comm]
    _ = χ*(nu h χ)⁻¹ := by rw [H]; group

/-- Both signed mode factors are one before the two signs are paired. -/
theorem parity {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    (axisCharacter h χ)⁻¹ (-1) = 1 ∧ (transverseCharacter h χ)⁻¹ (-1) = 1 := by
  simp only [axisCharacter,transverseCharacter,inv_pow,inv_inv]
  exact ⟨InducingPairData.square_even _,InducingPairData.square_even _⟩

/-- The scalar character carried by this axis-transverse choice. -/
def psi {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :=
  mu h χ * (nu h χ)⁻¹

/-- The scalar character comes with the actual even inducing pair, including its conductor bound. -/
theorem admissible {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) : InducingPairData.Admissible χ (psi h χ) :=
  ⟨mu h χ,nu h χ,pair h χ,rfl,level h χ,(even h χ).1,(even h χ).2⟩

end DirichletWeylBound.MixedInducingPair
