module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group

/-!
# Centraliser bound from an orbit and a conjugacy-class lower bound

If a finite group `H` of a group `Γ` acting on `V` contains `a`, the centraliser `C` of `a` in `H`
moves `v` only inside a set `T`, and the stabiliser of `v` in `H` has `n` elements `s i` with
pairwise distinct conjugates `s i * a * (s i)⁻¹`, then `|C| · n ≤ |T| · |Stab_H v|`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open MulAction

/-- `|C| · n ≤ |T| · |Stab_H v|`; see the module docstring. -/
theorem card_cent_mul_le {Γ V : Type*} [Group Γ] [MulAction Γ V] (H : Subgroup Γ) [Finite H]
    (a : Γ) (v : V) (T : Set V) (hTfin : T.Finite)
    (hT : ∀ g ∈ Subgroup.centralizer ({a} : Set Γ) ⊓ H, g • v ∈ T)
    {n : ℕ} (s : Fin n → Γ) (hs : ∀ i, s i ∈ H ⊓ stabilizer Γ v)
    (hinj : Function.Injective fun i => s i * a * (s i)⁻¹) :
    Nat.card ↥(Subgroup.centralizer ({a} : Set Γ) ⊓ H) * n ≤
      T.ncard * Nat.card ↥(H ⊓ stabilizer Γ v) := by
  set C := Subgroup.centralizer ({a} : Set Γ) ⊓ H with hC
  set S := stabilizer Γ v with hS
  set K0 := C ⊓ S with hK0
  -- step 1: |C| = [C : K0] * |K0|, [C : K0] ≤ |T|
  have h1 : Nat.card C ≤ T.ncard * Nat.card K0 := by
    have e : stabilizer C v = K0.subgroupOf C := by
      rw [← stabilizer_subgroupOf, hK0, hS, Subgroup.inf_subgroupOf_left]
    have hidx : (K0.subgroupOf C).index ≤ T.ncard := by
      rw [← e, index_stabilizer]
      refine Set.ncard_le_ncard ?_ hTfin
      rintro _ ⟨g, rfl⟩
      exact hT g g.2
    have hc : Nat.card (K0.subgroupOf C) = Nat.card K0 :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    have := (K0.subgroupOf C).index_mul_card
    rw [hc] at this
    rw [← this]
    exact Nat.mul_le_mul_right _ hidx
  -- step 2: n ≤ [S' : K0]
  set S' := H ⊓ S with hS'
  haveI : Finite S' := Finite.of_injective (Subgroup.inclusion (inf_le_left : S' ≤ H))
    (Subgroup.inclusion_injective _)
  have hK0S' : K0 ≤ S' := fun x hx => ⟨(Subgroup.mem_inf.1 hx).1.2, hx.2⟩
  have h2 : n * Nat.card K0 ≤ Nat.card S' := by
    have hc : Nat.card (K0.subgroupOf S') = Nat.card K0 :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK0S').toEquiv
    have := (K0.subgroupOf S').index_mul_card
    rw [hc] at this
    rw [← this]
    refine Nat.mul_le_mul_right _ ?_
    rw [Subgroup.index_eq_card]
    have hinj' : Function.Injective fun i : Fin n =>
        (QuotientGroup.mk (⟨s i, hs i⟩ : S') : S' ⧸ K0.subgroupOf S') := by
      intro i j hij
      apply hinj
      have hm := QuotientGroup.eq.1 hij
      have hm' : ((⟨s i, hs i⟩ : S')⁻¹ * ⟨s j, hs j⟩ : S') ∈ K0.subgroupOf S' := hm
      have hc : ((s i)⁻¹ * s j) ∈ K0 := hm'
      have := (Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hc).1).1)
      simp only
      -- (s i)⁻¹ s j commutes with a
      have h3 : (s i)⁻¹ * s j * a = a * ((s i)⁻¹ * s j) := this
      calc s i * a * (s i)⁻¹ = s i * (a * ((s i)⁻¹ * s j)) * (s j)⁻¹ := by group
        _ = s i * ((s i)⁻¹ * s j * a) * (s j)⁻¹ := by rw [h3]
        _ = s j * a * (s j)⁻¹ := by group
    simpa using Nat.card_le_card_of_injective _ hinj'
  calc Nat.card C * n ≤ (T.ncard * Nat.card K0) * n := Nat.mul_le_mul_right _ h1
    _ = T.ncard * (n * Nat.card K0) := by ring
    _ ≤ T.ncard * Nat.card S' := Nat.mul_le_mul_left _ h2

end CFSG.LeanEval.Ore.M3B
