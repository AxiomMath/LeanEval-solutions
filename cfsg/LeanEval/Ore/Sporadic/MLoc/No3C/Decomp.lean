module

public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Involutions of `C(k)` lie in `C(α) ∩ C(k)`

If `α` inverts the order-3 element `k` and `|C(k)| ≤ 3 |C(α) ∩ C(k)|`, then `C(k) = ⟨k⟩ (C(α) ∩ C(k))`
(three cosets), so every involution of `C(k)` lies in `C(α) ∩ C(k)`.
-/

public section

namespace CFSG.LeanEval.Ore.M.No3C

open Subgroup

theorem mem_inf_of_involution {G : Type*} [Group G] [Finite G] {k α t : G} (hk3 : orderOf k = 3)
    (hαk : α * k * α⁻¹ = k⁻¹)
    (hcard : Nat.card (centralizer ({k} : Set G)) ≤
      3 * Nat.card ↥(centralizer ({α} : Set G) ⊓ centralizer ({k} : Set G)))
    (ht2 : orderOf t = 2) (htk : k * t = t * k) :
    t ∈ centralizer ({α} : Set G) ⊓ centralizer ({k} : Set G) := by
  classical
  set L : Subgroup G := centralizer ({k} : Set G) with hL
  set H : Subgroup G := centralizer ({α} : Set G) ⊓ L with hH
  have hHL : H ≤ L := inf_le_right
  have hk3' : k ^ 3 = 1 := by rw [← hk3]; exact pow_orderOf_eq_one k
  have hkL : k ∈ L := mem_centralizer_singleton_iff.2 rfl
  have hkH : k ∉ H := by
    intro h
    have h1 : α * k = k * α := (mem_centralizer_singleton_iff.1 (mem_inf.1 h).1).symm
    have h2 : k = k⁻¹ := by
      calc k = α * k * α⁻¹ := by rw [h1]; group
        _ = k⁻¹ := hαk
    have h3 : k ^ 2 = 1 := by
      have : k * k = 1 := by
        calc k * k = k * k⁻¹ := by rw [← h2]
          _ = 1 := mul_inv_cancel k
      simpa [sq] using this
    have h4 : orderOf k ∣ 2 := orderOf_dvd_of_pow_eq_one h3
    rw [hk3] at h4
    omega
  have hk2H : k ^ 2 ∉ H := by
    intro h
    apply hkH
    have : k = (k ^ 2)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ']
      exact hk3'
    rw [this]; exact H.inv_mem h
  have ht1 : t * t = 1 := by
    have := pow_orderOf_eq_one t
    rwa [ht2, sq] at this
  have htL : t ∈ L := mem_centralizer_singleton_iff.2 htk.symm
  -- index count
  set H' : Subgroup ↥L := H.subgroupOf L with hH'
  have hcardH' : Nat.card H' = Nat.card H :=
    Nat.card_congr (subgroupOfEquivOfLe hHL).toEquiv
  have hcardL : Nat.card ↥L = Nat.card H' * H'.index := (card_mul_index H').symm
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hidx : H'.index ≤ 3 := by
    by_contra hlt
    push Not at hlt
    have : 3 * Nat.card H < Nat.card H' * H'.index := by
      rw [hcardH']; nlinarith
    omega
  let kL : ↥L := ⟨k, hkL⟩
  let tL : ↥L := ⟨t, htL⟩
  have key : ∀ a b : ↥L, (QuotientGroup.mk a : ↥L ⧸ H') = QuotientGroup.mk b ↔
      ((a : G)⁻¹ * (b : G)) ∈ H := by
    intro a b
    rw [QuotientGroup.eq, hH', mem_subgroupOf]
    simp
  letI : Fintype (↥L ⧸ H') := Fintype.ofFinite _
  have hcq : Fintype.card (↥L ⧸ H') ≤ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact hidx
  let f : Fin 4 → ↥L ⧸ H' := ![QuotientGroup.mk 1, QuotientGroup.mk kL, QuotientGroup.mk (kL ^ 2),
    QuotientGroup.mk tL]
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [Fintype.card_fin]; omega)
  have hk4 : k ^ 4 = k := by
    calc k ^ 4 = k ^ 3 * k := by rw [pow_succ]
      _ = k := by rw [hk3', one_mul]
  have s01 : f 0 ≠ f 1 := by
    intro h
    have h' := (key 1 kL).1 h
    apply hkH
    simpa [kL] using h'
  have s02 : f 0 ≠ f 2 := by
    intro h
    have h' := (key 1 (kL ^ 2)).1 h
    apply hk2H
    simpa [kL] using h'
  have s12 : f 1 ≠ f 2 := by
    intro h
    have h' := (key kL (kL ^ 2)).1 h
    apply hkH
    have : k⁻¹ * k ^ 2 = k := by rw [pow_two, ← mul_assoc, inv_mul_cancel, one_mul]
    simpa [kL, this] using h'
  -- `t` in the coset of `k^a` forces `t ∈ H`
  have hcomm : ∀ h ∈ H, k * h = h * k := fun h hh =>
    (mem_centralizer_singleton_iff.1 (hHL hh)).symm
  have hmain : ∀ x : Fin 3, f (Fin.castSucc x) = f 3 → t ∈ H := by
    intro x hx
    simp only [f, ne_eq] at hx
    fin_cases x
    · simp only [Fin.zero_eta, Fin.castSucc_zero, Matrix.cons_val_zero] at hx
      have := (key _ _).1 hx
      simpa using this
    · exfalso
      have hx' := (key _ _).1 hx
      simp only [Fin.mk_one, Fin.castSucc_one, Matrix.cons_val_one, kL, tL] at hx'
      set h := k⁻¹ * t with hhdef
      have het : t = k * h := by rw [hhdef]; group
      have hc := hcomm h hx'
      have h1 : k * k * (h * h) = 1 := by
        calc k * k * (h * h) = k * (k * h) * h := by group
          _ = k * (h * k) * h := by rw [hc]
          _ = (k * h) * (k * h) := by group
          _ = 1 := by rw [← het]; exact ht1
      apply hk2H
      have : k ^ 2 = (h * h)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, sq]; exact h1
      rw [this]
      exact H.inv_mem (H.mul_mem hx' hx')
    · exfalso
      have hx' := (key _ _).1 hx
      simp only [Fin.reduceFinMk, Fin.castSucc_mk, Matrix.cons_val_two, kL, tL] at hx'
      set h := (k ^ 2)⁻¹ * t with hhdef
      have het : t = k ^ 2 * h := by rw [hhdef]; group
      have hc := hcomm h hx'
      have h1 : k * (h * h) = 1 := by
        have e1 : (k ^ 2 * h) * (k ^ 2 * h) = k ^ 4 * (h * h) := by
          have hc2 : h * k ^ 2 = k ^ 2 * h := by
            have : Commute (k ^ 2) h := (show Commute k h from hc).pow_left 2
            exact this.eq.symm
          calc (k ^ 2 * h) * (k ^ 2 * h) = k ^ 2 * (h * k ^ 2) * h := by group
            _ = k ^ 2 * (k ^ 2 * h) * h := by rw [hc2]
            _ = k ^ 4 * (h * h) := by group
        rw [← het, ht1, hk4] at e1
        exact e1.symm
      apply hkH
      have : k = (h * h)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one]; exact h1
      rw [this]
      exact H.inv_mem (H.mul_mem hx' hx')
  have hcase : ∀ a b : Fin 4, a ≠ b → f a = f b → t ∈ H := by
    intro a b hab hf
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd rfl hab
      | exact absurd hf s01
      | exact absurd hf.symm s01
      | exact absurd hf s02
      | exact absurd hf.symm s02
      | exact absurd hf s12
      | exact absurd hf.symm s12
      | exact hmain 0 hf
      | exact hmain 1 hf
      | exact hmain 2 hf
      | exact hmain 0 hf.symm
      | exact hmain 1 hf.symm
      | exact hmain 2 hf.symm
  exact hcase i j hij hfij

end CFSG.LeanEval.Ore.M.No3C
