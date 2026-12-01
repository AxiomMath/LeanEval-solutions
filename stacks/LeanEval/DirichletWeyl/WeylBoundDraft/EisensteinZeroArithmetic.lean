module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinZeroArithmetic

open Complex KloostermanPoisson CompleteCharacterSum Classical

/-- The square of the nebentypus, restricted to units of the actual Kloosterman modulus. -/
def zeroUnitCharacter {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) : (ZMod (q*r))ˣ →* ℂ :=
  ((DirichletCharacter.changeLevel (dvd_mul_right q r) (χ^2)).toMonoidHom).comp
    (Units.coeHom (ZMod (q*r)))

theorem zeroUnitCharacter_apply {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (u : (ZMod (q*r))ˣ) :
    zeroUnitCharacter χ u = χ (toModulus q r (u : ZMod (q*r))) ^ 2 := by
  change (DirichletCharacter.changeLevel (dvd_mul_right q r) (χ^2)) u = _
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
  rw [MulChar.pow_apply' _ two_ne_zero]
  rfl

theorem zeroUnitCharacter_eq_one_iff {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) : zeroUnitCharacter (r := r) χ = 1 ↔ χ^2 = 1 := by
  rw [← DirichletCharacter.changeLevel_eq_one_iff (dvd_mul_right q r)]
  constructor
  · intro h
    apply MulChar.ext
    intro u
    have hu := DFunLike.congr_fun h u
    simpa [zeroUnitCharacter] using hu
  · intro h
    ext u
    simp [zeroUnitCharacter, h]

/-- Exact zero-frequency arithmetic, including the principal-square case. -/
theorem twistedKloosterman_zero_zero {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) :
    twistedKloosterman (r := r) χ 0 0 =
      if χ^2 = 1 then (Nat.totient (q*r) : ℂ) else 0 := by
  classical
  have h : twistedKloosterman (r := r) χ 0 0 = ∑ u, zeroUnitCharacter (r := r) χ u := by
    simp only [twistedKloosterman, zero_mul, zero_add, AddChar.map_zero_eq_one, mul_one,
      zeroUnitCharacter_apply]
  rw [h, sum_hom_units, zeroUnitCharacter_eq_one_iff]
  split_ifs <;> simp [ZMod.card_units_eq_totient]

end DirichletWeylBound.EisensteinZeroArithmetic
