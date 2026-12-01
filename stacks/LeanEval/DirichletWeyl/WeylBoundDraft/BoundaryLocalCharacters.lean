module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeBoundaryCharacters
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareBoundaryClassification
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareInverseSquarePrimitive
public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitBoundaryCharacters
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryScalarSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterModFour

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryLocalCharacters

open Complex

/-- The abstract prime-level scalar character alternative, with its zero support discharged. -/
theorem prime {p : ℕ} [Fact p.Prime]
    (K : ZMod p → ZMod p → ℂ) (κ ψ : DirichletCharacter ℂ p)
    (hU : ∀ c d b, K c (c*b+d)=K c d)
    (hD : ∀ (u : (ZMod p)ˣ) c d,
      K (((u⁻¹ : (ZMod p)ˣ) : ZMod p)*c) ((u : ZMod p)*d)=K c d*κ (u : ZMod p))
    (hS : ∀ a c d, K (a*c) (a*d)=ψ a*K c d)
    (hne : ∃ c d, K c d ≠ 0) : ψ = κ ∨ ψ = κ⁻¹ := by
  apply PrimeBoundaryCharacters.character_eq K κ ψ hU hD ?_ (fun u => hS u) hne
  simpa only [zero_mul, ψ.map_nonunit not_isUnit_zero] using hS 0 0 0

/-- Odd prime-square scalar alternatives with genuine primitivity and full scaling support. -/
theorem prime_square {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℂ (p^2)) (hχ : χ.IsPrimitive)
    (K : ZMod (p^2) → ZMod (p^2) → ℂ) (ψ : DirichletCharacter ℂ (p^2))
    (hU : ∀ c d b, K c (c*b+d)=K c d)
    (hD : ∀ (u : (ZMod (p^2))ˣ) c d,
      K (((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2))*c) ((u : ZMod (p^2))*d)=
        K c d*((χ⁻¹)^2) (u : ZMod (p^2)))
    (hS : ∀ a c d, K (a*c) (a*d)=ψ a*K c d)
    (hne : ∃ c d, K c d ≠ 0) : ψ = (χ⁻¹)^2 ∨ ψ = ((χ⁻¹)^2)⁻¹ := by
  exact UnitBoundaryCharacters.character_eq K ((χ⁻¹)^2) ψ
    (PrimeSquareBoundaryClassification.value K ((χ⁻¹)^2) hU hD
      (BoundaryScalarSupport.prime_square K ψ hS)
      (PrimeSquareInverseSquarePrimitive.middle_zero hp2 χ hχ K hU hD))
    hD (fun u => hS u) hne

/-- At four the inverse-square diagonal law forces the principal scalar character. -/
theorem four (χ : DirichletCharacter ℂ 4) (K : ZMod 4 → ZMod 4 → ℂ)
    (ψ : DirichletCharacter ℂ 4)
    (hD : ∀ (u : (ZMod 4)ˣ) c d,
      K (((u⁻¹ : (ZMod 4)ˣ) : ZMod 4)*c) ((u : ZMod 4)*d)=
        K c d*((χ⁻¹)^2) (u : ZMod 4))
    (hS : ∀ a c d, K (a*c) (a*d)=ψ a*K c d)
    (hne : ∃ c d, K c d ≠ 0) : ψ = 1 := by
  apply CharacterModFour.even_eq_one
  obtain ⟨c,d,hcd⟩ := hne
  have hd := hD (-1) c d
  rw [CharacterModFour.square_eq_one] at hd
  have hs := hS (-1) c d
  have he : K (-c) (-d) = K c d := by
    simpa only [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_one_mul,
      MulChar.one_apply (isUnit_one.neg), mul_one] using hd
  change ψ (-1) = 1
  apply mul_right_cancel₀ hcd
  simpa only [neg_one_mul, he, one_mul] using hs.symm

end DirichletWeylBound.BoundaryLocalCharacters
