module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Group

/-!
# Fusion: basic counting lemmas

Fibre-counting for maps (`card_eq_mul_of_fibres`), the set `{x | x⁻¹ g x ∈ K}`, and the fixed-point
criterion `g • xK = xK ↔ x⁻¹ g x ∈ K` on cosets.
-/

public section

namespace CFSG.LeanEval.Ore

/-- A map with all fibres of size `n` has `|source| = |target| * n`. -/
theorem card_eq_mul_of_fibres {S T : Type*} [Finite S] [Finite T] (f : S → T) (n : ℕ)
    (h : ∀ t, Nat.card {s // f s = t} = n) : Nat.card S = Nat.card T * n := by
  classical
  have := Fintype.ofFinite T
  have e := Equiv.sigmaFiberEquiv f
  rw [← Nat.card_congr e, Nat.card_sigma]
  simp [h, Nat.card_eq_fintype_card]

variable {G : Type*} [Group G]

/-- The double-counting set `{x | x⁻¹ g x ∈ K}`. -/
def conjIntoSet (g : G) (K : Subgroup G) : Type _ := {x : G // x⁻¹ * g * x ∈ K}

/-- `g` fixes the coset `xK` iff `x⁻¹ g x ∈ K`. -/
theorem smul_quotient_mk_eq_iff (g x : G) (K : Subgroup G) :
    g • (x : G ⧸ K) = (x : G ⧸ K) ↔ x⁻¹ * g * x ∈ K := by
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul]
  have : (g * x)⁻¹ * x = (x⁻¹ * g * x)⁻¹ := by group
  rw [this, inv_mem_iff]

/-- Each fibre of `G → G ⧸ K` has `|K|` elements. -/
theorem card_fibre_quotient (K : Subgroup G) (q : G ⧸ K) :
    Nat.card {x : G // (x : G ⧸ K) = q} = Nat.card K := by
  induction q using QuotientGroup.induction_on with
  | H y =>
    refine Nat.card_congr
      { toFun := fun x => ⟨y⁻¹ * x.1, QuotientGroup.eq.mp x.2.symm⟩
        invFun := fun k => ⟨y * k.1, ?_⟩
        left_inv := fun x => by simp
        right_inv := fun k => by simp }
    exact (QuotientGroup.eq.mpr (by simp)).symm

end CFSG.LeanEval.Ore
