module

public import CFSG.LieType.Steinberg.Minuscule.Valid

/-!
# The A₂ ⊂ E₆ on nodes `0, 2`: chain data of the 27-dimensional module (route P, ²E₆ Levi)

`V₂₇|_{A₂}` is `3 · std ⊕ 3 · std* ⊕ 9 · triv`.  For a weight `x` we record its type, its slot in
its 3-chain, and the chain itself, via the Weyl table (`sRefl`).  All finite facts by `decide +kernel`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley

local instance : NeZero Tag.E6.rank := ⟨by decide +kernel⟩
local instance : NeZero e6Data.d := ⟨by decide +kernel⟩

/-- the reflection `s_i` on weights -/
@[expose] def sR (i : Fin (Tag.rank .E6)) (x : Fin e6Data.d) : Fin e6Data.d :=
  Fin.ofNat e6Data.d (e6Data.weyl x i)

theorem sR_eq (i : Fin (Tag.rank .E6)) (x : Fin e6Data.d) : sR i x = e6Data_valid.sRefl i x := by
  apply Fin.ext
  have h := (e6Data_valid.sRefl i x).2
  rw [e6Data_valid.sRefl_val] at h
  simp only [sR, Fin.ofNat, e6Data_valid.sRefl_val]
  exact Nat.mod_eq_of_lt h

/-- the two simple roots of the A₂: `α₀` and `α₂` -/
@[expose] def nA : Fin (Tag.rank .E6) := 0
@[expose] def nC : Fin (Tag.rank .E6) := 2

@[expose] def pat (x : Fin e6Data.d) : ℤ × ℤ := (e6Data.wt x nA, e6Data.wt x nC)

/-- 0: standard chain, 1: dual chain, 2: trivial -/
@[expose] def ty (x : Fin e6Data.d) : Fin 3 :=
  if pat x = (1, 0) ∨ pat x = (-1, 1) ∨ pat x = (0, -1) then 0
  else if pat x = (0, 1) ∨ pat x = (1, -1) ∨ pat x = (-1, 0) then 1 else 2

/-- position in the chain -/
@[expose] def slot (x : Fin e6Data.d) : Fin 3 :=
  if pat x = (1, 0) ∨ pat x = (0, 1) then 0
  else if pat x = (-1, 1) ∨ pat x = (1, -1) then 1 else 2

/-- the first element of the chain through `x` -/
@[expose] def top (x : Fin e6Data.d) : Fin e6Data.d :=
  if pat x = (-1, 1) then sR nA x
  else if pat x = (0, -1) then sR nA (sR nC x)
  else if pat x = (1, -1) then sR nC x
  else if pat x = (-1, 0) then sR nC (sR nA x) else x

/-- the chain of a top element: standard `t, s₀ t, s₂ s₀ t`, dual `t, s₂ t, s₀ s₂ t` -/
@[expose] def chn (t : Fin e6Data.d) (ty : Fin 3) (i : Fin 3) : Fin e6Data.d :=
  if i = 0 then t
  else if i = 1 then (if ty = 0 then sR nA t else sR nC t)
  else (if ty = 0 then sR nC (sR nA t) else sR nA (sR nC t))

theorem pat_cases : ∀ x : Fin e6Data.d, pat x = (1, 0) ∨ pat x = (-1, 1) ∨ pat x = (0, -1) ∨
    pat x = (0, 1) ∨ pat x = (1, -1) ∨ pat x = (-1, 0) ∨ pat x = (0, 0) := by decide +kernel

/-- the chain through `x` contains `x` at its slot -/
theorem chn_slot : ∀ x : Fin e6Data.d, ty x ≠ 2 → chn (top x) (ty x) (slot x) = x := by
  decide +kernel

/-- chain elements have the right type, slot and top -/
theorem chn_ty : ∀ x : Fin e6Data.d, ty x ≠ 2 → ∀ i, ty (chn (top x) (ty x) i) = ty x := by
  decide +kernel

theorem chn_slot' : ∀ x : Fin e6Data.d, ty x ≠ 2 → ∀ i, slot (chn (top x) (ty x) i) = i := by
  decide +kernel

theorem chn_top : ∀ x : Fin e6Data.d, ty x ≠ 2 → ∀ i, top (chn (top x) (ty x) i) = top x := by
  decide +kernel

/-- chain tables per weight pattern: type, slot and the three chain elements -/
@[expose, reducible] def ChainP (x : Fin e6Data.d) (t s : Fin 3) (c0 c1 c2 : Fin e6Data.d) : Prop :=
  ty x = t ∧ slot x = s ∧ chn (top x) (ty x) 0 = c0 ∧ chn (top x) (ty x) 1 = c1 ∧
    chn (top x) (ty x) 2 = c2

theorem chain_10 : ∀ x : Fin e6Data.d, pat x = (1, 0) →
    ChainP x 0 0 x (sR nA x) (sR nC (sR nA x)) := by decide +kernel
theorem chain_m11 : ∀ x : Fin e6Data.d, pat x = (-1, 1) →
    ChainP x 0 1 (sR nA x) x (sR nC x) := by decide +kernel
theorem chain_0m1 : ∀ x : Fin e6Data.d, pat x = (0, -1) →
    ChainP x 0 2 (sR nA (sR nC x)) (sR nC x) x := by decide +kernel
theorem chain_01 : ∀ x : Fin e6Data.d, pat x = (0, 1) →
    ChainP x 1 0 x (sR nC x) (sR nA (sR nC x)) := by decide +kernel
theorem chain_1m1 : ∀ x : Fin e6Data.d, pat x = (1, -1) →
    ChainP x 1 1 (sR nC x) x (sR nA x) := by decide +kernel
theorem chain_m10 : ∀ x : Fin e6Data.d, pat x = (-1, 0) →
    ChainP x 1 2 (sR nC (sR nA x)) (sR nA x) x := by decide +kernel
theorem chain_00 : ∀ x : Fin e6Data.d, pat x = (0, 0) → ty x = 2 := by decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
