module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic

/-! `F9 = 𝔽₃[ω]/(ω² = ω + 1)` as a computable ring (decidable equality, for kernel tables). -/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

/-- The field with nine elements, realised as `𝔽₃[X]/(X² = X + 1)`, i.e. `QuadraticAlgebra (ZMod 3) 1 1`. -/
abbrev F9 := QuadraticAlgebra (ZMod 3) 1 1

instance : DecidableEq F9 := inferInstance

@[expose] def F9.equivPair : F9 ≃ ZMod 3 × ZMod 3 where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl


/-- the element `c₀ + c₁ ω` with `c = c₀ + 3 c₁` -/
@[expose] def fe (c : ℕ) : F9 := ⟨(c : ZMod 3), ((c / 3 : ℕ) : ZMod 3)⟩

end CFSG.LeanEval.Ore.SUn.Small2.Q3
