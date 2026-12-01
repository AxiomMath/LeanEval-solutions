module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterCRT

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryCRTSlice

open Complex CharacterCRT

variable {m n : ℕ}

/-- A fixed second CRT row, retaining the entire first local row. -/
def leftSlice (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (K : ZMod (m*n) → ZMod (m*n) → ℂ) (c₂ d₂ : ZMod n)
    (c₁ d₁ : ZMod m) : ℂ := K (e.symm (c₁,c₂)) (e.symm (d₁,d₂))

/-- The actual global unit acting only on the first CRT factor. -/
def leftUnit (e : ZMod (m*n) ≃+* ZMod m × ZMod n) (u : (ZMod m)ˣ) : (ZMod (m*n))ˣ where
  val := e.symm (u,1)
  inv := e.symm ((u⁻¹ : (ZMod m)ˣ),1)
  val_inv := by rw [← map_mul]; simp
  inv_val := by rw [← map_mul]; simp

/-- Full global upper-unipotent covariance restricts to each local slice. -/
theorem unipotent (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (K : ZMod (m*n) → ZMod (m*n) → ℂ)
    (hU : ∀ c d b, K c (c*b+d)=K c d) (c₂ d₂ : ZMod n) :
    ∀ c d b, leftSlice e K c₂ d₂ c (c*b+d)=leftSlice e K c₂ d₂ c d := by
  intro c d b
  have h := hU (e.symm (c,c₂)) (e.symm (d,d₂)) (e.symm (b,0))
  simpa only [leftSlice, ← map_mul, ← map_add, Prod.mk_mul_mk, Prod.mk_add_mk,
    mul_zero, zero_add] using h

/-- Full global diagonal covariance restricts with the genuine CRT character factor. -/
theorem diagonal (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (K : ZMod (m*n) → ZMod (m*n) → ℂ) (κ : DirichletCharacter ℂ (m*n))
    (hD : ∀ (u : (ZMod (m*n))ˣ) c d,
      K (((u⁻¹ : (ZMod (m*n))ˣ) : ZMod (m*n))*c) ((u : ZMod (m*n))*d)=K c d*κ (u : ZMod (m*n)))
    (c₂ d₂ : ZMod n) :
    ∀ (u : (ZMod m)ˣ) c d,
      leftSlice e K c₂ d₂ (((u⁻¹ : (ZMod m)ˣ) : ZMod m)*c) ((u : ZMod m)*d)=
        leftSlice e K c₂ d₂ c d * leftFactor e κ (u : ZMod m) := by
  intro u c d
  have h := hD (leftUnit e u) (e.symm (c,c₂)) (e.symm (d,d₂))
  change K (e.symm ((↑u⁻¹ : ZMod m),1)*e.symm (c,c₂))
    (e.symm ((u : ZMod m),1)*e.symm (d,d₂)) = _ at h
  change K (e.symm (((↑u⁻¹ : ZMod m)*c),c₂)) (e.symm (((u : ZMod m)*d),d₂)) =
    K (e.symm (c,c₂)) (e.symm (d,d₂)) * κ (e.symm ((u : ZMod m),1))
  simpa only [leftUnit, ← map_mul, Prod.mk_mul_mk, one_mul] using h

/-- The original scalar character restricts to each local slice. -/
theorem scaling (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (K : ZMod (m*n) → ZMod (m*n) → ℂ) (ψ : DirichletCharacter ℂ (m*n))
    (hS : ∀ a c d, K (a*c) (a*d)=ψ a*K c d) (c₂ d₂ : ZMod n) :
    ∀ a c d, leftSlice e K c₂ d₂ (a*c) (a*d)=leftFactor e ψ a*leftSlice e K c₂ d₂ c d := by
  intro a c d
  have h := hS (e.symm (a,1)) (e.symm (c,c₂)) (e.symm (d,d₂))
  change K (e.symm (a*c,c₂)) (e.symm (a*d,d₂)) =
    ψ (e.symm (a,1)) * K (e.symm (c,c₂)) (e.symm (d,d₂))
  simpa only [← map_mul, Prod.mk_mul_mk, one_mul] using h

/-- The restricted inverse-square character is the inverse square of the restricted character. -/
theorem inverse_square (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (χ : DirichletCharacter ℂ (m*n)) :
    leftFactor e ((χ⁻¹)^2) = ((leftFactor e χ)⁻¹)^2 := by
  apply MulChar.ext
  intro u
  change ((χ⁻¹)^2) (e.symm ((u : ZMod m),1)) = _
  rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),
    MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),
    MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv']
  rfl

end DirichletWeylBound.BoundaryCRTSlice
