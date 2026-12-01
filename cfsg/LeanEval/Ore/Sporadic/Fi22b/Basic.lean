module

public import CFSG.Certificates.Kernel.Spor.RawOrbHead
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fi22: basic notions for the 3510-point packed action

Permutations of `Fin 3510` are packed natural numbers (12 bits per point, the corpus's
`pg`/`pcomp`/`pidn`); `PR x σ` says that `x` codes `σ`.  The stabiliser chain is given by the
corpus level data `LR`, `TR`, `TRI` (`rpt`/`rcnt`/`roff`); the base points are `bpt j = pg BP j`.

-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open Equiv CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb

abbrev P := Perm (Fin 3510)

/-- Image of a point (junk `k` if out of range). -/
@[expose] def app (x : P) (k : ℕ) : ℕ := if h : k < 3510 then (x ⟨k, h⟩).val else k

theorem app_lt (x : P) {k : ℕ} (hk : k < 3510) : app x k < 3510 := by
  simp [app, hk]

theorem app_mul (x y : P) (k : ℕ) : app (x * y) k = app x (app y k) := by
  by_cases hk : k < 3510
  · have h2 : app y k < 3510 := app_lt y hk
    simp [app, hk, h2]
  · simp [app, hk]

theorem app_one (k : ℕ) : app (1 : P) k = k := by
  by_cases hk : k < 3510 <;> simp [app, hk]

theorem app_inv_app (x : P) (k : ℕ) : app x⁻¹ (app x k) = k := by
  rw [← app_mul, inv_mul_cancel, app_one]

theorem app_app_inv (x : P) (k : ℕ) : app x (app x⁻¹ k) = k := by
  rw [← app_mul, mul_inv_cancel, app_one]

theorem app_inj (x : P) {a b : ℕ} (ha : a < 3510) (hb : b < 3510) (h : app x a = app x b) :
    a = b := by
  have := congrArg (app x⁻¹) h
  rwa [app_inv_app, app_inv_app] at this

/-- `x` is the packed code of `σ`. -/
@[expose] def PR (x : ℕ) (σ : P) : Prop := PRep 3510 12 x σ

@[expose] noncomputable def dg (c k : ℕ) : ℕ := pg 12 (mask 12) c k

@[expose] noncomputable def mc (s t : ℕ) : ℕ := pcomp 3510 12 (mask 12) s t

@[expose] noncomputable def idC : ℕ := pidn 3510 12

theorem dg_pr {x : ℕ} {σ : P} (h : PR x σ) {k : ℕ} (hk : k < 3510) : dg x k = app σ k := by
  have := h ⟨k, hk⟩
  simpa [dg, app, hk] using this

theorem mc_pr {x y : ℕ} {σ τ : P} (hx : PR x σ) (hy : PR y τ) : PR (mc x y) (σ * τ) :=
  prep_pcomp (by norm_num) hx hy

theorem idC_pr : PR idC 1 := prep_pidn (by norm_num) (by norm_num)

theorem pr_unique {x : ℕ} {σ τ : P} (h1 : PR x σ) (h2 : PR x τ) : σ = τ :=
  Equiv.ext fun i => Fin.ext ((h1 i).symm.trans (h2 i))

/-! ### The search -/

/-- Point label of `p` for level `j` (12 bits per point). -/
@[expose] def tlab (LT : ℕ → ℕ) (j p : ℕ) : ℕ := Nat.shiftRight (LT j) (12 * p) % 4096

/-- Adjacency in the orbital graph. -/
@[expose] def adjb (ADJ : ℕ → ℕ) (p q : ℕ) : Bool := Nat.testBit (ADJ p) q

end CFSG.LeanEval.Ore.Fi22S
