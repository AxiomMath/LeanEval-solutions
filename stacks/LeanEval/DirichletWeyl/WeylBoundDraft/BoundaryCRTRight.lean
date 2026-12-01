module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterCRT

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryCRTRight

open Complex CharacterCRT

variable {m n : ℕ}

def slice (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (K : ZMod (m*n) → ZMod (m*n) → ℂ) (c₁ d₁ : ZMod m)
    (c₂ d₂ : ZMod n) : ℂ := K (e.symm (c₁,c₂)) (e.symm (d₁,d₂))

def unit (e : ZMod (m*n) ≃+* ZMod m × ZMod n) (u : (ZMod n)ˣ) : (ZMod (m*n))ˣ where
  val := e.symm (1,u)
  inv := e.symm (1,(u⁻¹ : (ZMod n)ˣ))
  val_inv := by rw [← map_mul]; simp
  inv_val := by rw [← map_mul]; simp

theorem unipotent (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (K : ZMod (m*n) → ZMod (m*n) → ℂ)
    (hU : ∀ c d b, K c (c*b+d)=K c d) (c₁ d₁ : ZMod m) :
    ∀ c d b, slice e K c₁ d₁ c (c*b+d)=slice e K c₁ d₁ c d := by
  intro c d b
  have h := hU (e.symm (c₁,c)) (e.symm (d₁,d)) (e.symm (0,b))
  simpa only [slice, ← map_mul, ← map_add, Prod.mk_mul_mk, Prod.mk_add_mk,
    mul_zero, zero_add] using h

theorem diagonal (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (K : ZMod (m*n) → ZMod (m*n) → ℂ) (κ : DirichletCharacter ℂ (m*n))
    (hD : ∀ (u : (ZMod (m*n))ˣ) c d,
      K (((u⁻¹ : (ZMod (m*n))ˣ) : ZMod (m*n))*c) ((u : ZMod (m*n))*d)=K c d*κ (u : ZMod (m*n)))
    (c₁ d₁ : ZMod m) :
    ∀ (u : (ZMod n)ˣ) c d,
      slice e K c₁ d₁ (((u⁻¹ : (ZMod n)ˣ) : ZMod n)*c) ((u : ZMod n)*d)=
        slice e K c₁ d₁ c d * rightFactor e κ (u : ZMod n) := by
  intro u c d
  have h := hD (unit e u) (e.symm (c₁,c)) (e.symm (d₁,d))
  change K (e.symm (1,(↑u⁻¹ : ZMod n))*e.symm (c₁,c))
    (e.symm (1,(u : ZMod n))*e.symm (d₁,d)) = _ at h
  change K (e.symm (c₁,(↑u⁻¹ : ZMod n)*c)) (e.symm (d₁,(u : ZMod n)*d)) =
    K (e.symm (c₁,c)) (e.symm (d₁,d)) * κ (e.symm (1,(u : ZMod n)))
  simpa only [unit, ← map_mul, Prod.mk_mul_mk, one_mul] using h

theorem scaling (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (K : ZMod (m*n) → ZMod (m*n) → ℂ) (ψ : DirichletCharacter ℂ (m*n))
    (hS : ∀ a c d, K (a*c) (a*d)=ψ a*K c d) (c₁ d₁ : ZMod m) :
    ∀ a c d, slice e K c₁ d₁ (a*c) (a*d)=rightFactor e ψ a*slice e K c₁ d₁ c d := by
  intro a c d
  have h := hS (e.symm (1,a)) (e.symm (c₁,c)) (e.symm (d₁,d))
  change K (e.symm (c₁,a*c)) (e.symm (d₁,a*d)) =
    ψ (e.symm (1,a)) * K (e.symm (c₁,c)) (e.symm (d₁,d))
  simpa only [← map_mul, Prod.mk_mul_mk, one_mul] using h

theorem inverse_square (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (χ : DirichletCharacter ℂ (m*n)) :
    rightFactor e ((χ⁻¹)^2) = ((rightFactor e χ)⁻¹)^2 := by
  apply MulChar.ext
  intro u
  change ((χ⁻¹)^2) (e.symm (1,(u : ZMod n))) = _
  rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),
    MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),
    MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv']
  rfl

end DirichletWeylBound.BoundaryCRTRight
