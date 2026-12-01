module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterCRT
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTSlice
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryLocalCharacters

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryCRTCharacters

open Complex CharacterCRT BoundaryCRTSlice

/-- Prime-square factors of a nonzero global scalar component satisfy the exact local alternatives. -/
theorem left_prime_square {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hp2 : p ≠ 2) (hpn : (p^2).Coprime n)
    (χ ψ : DirichletCharacter ℂ ((p^2)*n)) (hχ : χ.IsPrimitive)
    (K : ZMod ((p^2)*n) → ZMod ((p^2)*n) → ℂ)
    (hU : ∀ c d b, K c (c*b+d)=K c d)
    (hD : ∀ (u : (ZMod ((p^2)*n))ˣ) c d,
      K (((u⁻¹ : (ZMod ((p^2)*n))ˣ) : ZMod ((p^2)*n))*c) ((u : ZMod ((p^2)*n))*d)=
        K c d*((χ⁻¹)^2) (u : ZMod ((p^2)*n)))
    (hS : ∀ a c d, K (a*c) (a*d)=ψ a*K c d)
    (hne : ∃ c d, K c d ≠ 0) :
    let e := ZMod.chineseRemainder hpn
    leftFactor e ψ = ((leftFactor e χ)⁻¹)^2 ∨
      leftFactor e ψ = (((leftFactor e χ)⁻¹)^2)⁻¹ := by
  let e := ZMod.chineseRemainder hpn
  obtain ⟨c,d,hcd⟩ := hne
  have hprim := (CharacterCRT.factors_isPrimitive hpn χ hχ).1
  have hd := diagonal e K ((χ⁻¹)^2) hD (e c).2 (e d).2
  rw [inverse_square] at hd
  apply BoundaryLocalCharacters.prime_square hp2 (leftFactor e χ) hprim
    (leftSlice e K (e c).2 (e d).2) (leftFactor e ψ)
    (unipotent e K hU _ _) hd (scaling e K ψ hS _ _)
  refine ⟨(e c).1, (e d).1, ?_⟩
  simpa only [leftSlice, Prod.mk.eta, e.symm_apply_apply] using hcd

/-- The prime-factor local character alternatives retain the genuine CRT factors. -/
theorem left_prime {p n : ℕ} [Fact p.Prime] [NeZero n] (hpn : p.Coprime n)
    (χ ψ : DirichletCharacter ℂ (p*n))
    (K : ZMod (p*n) → ZMod (p*n) → ℂ)
    (hU : ∀ c d b, K c (c*b+d)=K c d)
    (hD : ∀ (u : (ZMod (p*n))ˣ) c d,
      K (((u⁻¹ : (ZMod (p*n))ˣ) : ZMod (p*n))*c) ((u : ZMod (p*n))*d)=
        K c d*((χ⁻¹)^2) (u : ZMod (p*n)))
    (hS : ∀ a c d, K (a*c) (a*d)=ψ a*K c d)
    (hne : ∃ c d, K c d ≠ 0) :
    let e := ZMod.chineseRemainder hpn
    leftFactor e ψ = ((leftFactor e χ)⁻¹)^2 ∨
      leftFactor e ψ = (((leftFactor e χ)⁻¹)^2)⁻¹ := by
  let e := ZMod.chineseRemainder hpn
  obtain ⟨c,d,hcd⟩ := hne
  have hd := diagonal e K ((χ⁻¹)^2) hD (e c).2 (e d).2
  rw [inverse_square] at hd
  apply BoundaryLocalCharacters.prime (leftSlice e K (e c).2 (e d).2)
    (((leftFactor e χ)⁻¹)^2) (leftFactor e ψ)
    (unipotent e K hU _ _) hd (scaling e K ψ hS _ _)
  refine ⟨(e c).1, (e d).1, ?_⟩
  simpa only [leftSlice, Prod.mk.eta, e.symm_apply_apply] using hcd

/-- The four-factor of a nonzero scalar component is principal, with the other CRT row arbitrary. -/
theorem left_four {n : ℕ} [NeZero n] (hn : Nat.Coprime 4 n)
    (χ ψ : DirichletCharacter ℂ (4*n))
    (K : ZMod (4*n) → ZMod (4*n) → ℂ)
    (hD : ∀ (u : (ZMod (4*n))ˣ) c d,
      K (((u⁻¹ : (ZMod (4*n))ˣ) : ZMod (4*n))*c) ((u : ZMod (4*n))*d)=
        K c d*((χ⁻¹)^2) (u : ZMod (4*n)))
    (hS : ∀ a c d, K (a*c) (a*d)=ψ a*K c d)
    (hne : ∃ c d, K c d ≠ 0) : leftFactor (ZMod.chineseRemainder hn) ψ = 1 := by
  let e := ZMod.chineseRemainder hn
  obtain ⟨c,d,hcd⟩ := hne
  have hd := diagonal e K ((χ⁻¹)^2) hD (e c).2 (e d).2
  rw [inverse_square] at hd
  apply BoundaryLocalCharacters.four (leftFactor e χ) (leftSlice e K (e c).2 (e d).2)
    (leftFactor e ψ) hd (scaling e K ψ hS _ _)
  refine ⟨(e c).1, (e d).1, ?_⟩
  simpa only [leftSlice, Prod.mk.eta, e.symm_apply_apply] using hcd

end DirichletWeylBound.BoundaryCRTCharacters
