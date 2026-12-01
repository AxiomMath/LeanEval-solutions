module

public import LeanEval.Ore.Sporadic.B.P5A.Glue
public import LeanEval.Ore.Sporadic.HS.CarrierHS
public import LeanEval.Ore.Sporadic.Local.Absorb

/-!
# P5A: the inner part `⟨sFiveA⟩ E` of `C_B(sFiveA)` (Ore(HS) plus a normaliser element)

If `n ∈ B` conjugates `sFiveA` to `sFiveA ^ (m + 1)` (`5 ∤ m`) and centralises `E`, then every
`sFiveA ^ i * k` with `k ∈ E` is a commutator in `B`.  The element `n` is the one named
hypothesis (a B-level witness for the 5A-normaliser).
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance
open scoped commutatorElement

theorem subgroup_ore_of_equiv {G H : Type*} [Group G] [Group H] (E : Subgroup G) (eE : E ≃* H)
    (h : commutatorSet H = Set.univ) : ∀ k ∈ E, ∃ a ∈ E, ∃ b ∈ E, ⁅a, b⁆ = k := by
  have h' : commutatorSet ↥E = Set.univ := commutatorSet_eq_univ_of_mulEquiv eE h
  intro k hk
  have hmem : (⟨k, hk⟩ : E) ∈ commutatorSet ↥E := h' ▸ Set.mem_univ _
  obtain ⟨a, b, hab⟩ := hmem
  exact ⟨a, a.2, b, b.2, congrArg Subtype.val hab⟩

/-- Ore for `E ≃ HS`, in the form `Absorb` consumes. -/
theorem EFiveA_ore : ∀ k ∈ EFiveA, ∃ a ∈ EFiveA, ∃ b ∈ EFiveA, ⁅a, b⁆ = k := by
  obtain ⟨eE⟩ := EFiveA_equiv
  exact @subgroup_ore_of_equiv NativeSporadic.B NativeSporadic.HS _ _ EFiveA eE HS.ore_native

theorem P5A_inner (n : NativeSporadic.B) (m : ℕ) (hconj : n * sFiveA * n⁻¹ = sFiveA ^ (m + 1))
    (hcop : Nat.Coprime m 5) (hnE : ∀ k ∈ EFiveA, n * k = k * n) :
    ∀ i : ℕ, ∀ k ∈ EFiveA, sFiveA ^ i * k ∈ commutatorSet NativeSporadic.B :=
  pow_mul_mem_commutatorSet EFiveA sFiveA n 5 m (by norm_num) orderOf_sFiveA hconj hcop
    (fun k hk => (Subgroup.mem_centralizer_iff.mp (EFiveA_le hk)) sFiveA rfl) hnE EFiveA_ore

end CFSG.LeanEval.Ore.P5A
