module

public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveHN

/-!
# The centraliser of `t` in `C(k)` for `k` of class 5A

Generic: `k` of order 5 inverted by `α`, `H = C(α) ∩ C(k)` an `HN` (`HNInvolutions H`), `|C(k)| ≤ 5|H|`.
For an involution `t ∈ C(k)`, `|C(t) ∩ C(k)| = 5 · |C_H(t)| ∈ {5·177408000, 5·3686400}`.
-/

public section

namespace CFSG.LeanEval.Ore.M.L5B

open Subgroup CFSG.HardMathSupport.Dickson.I271.TabMFive

/-- For `k` of order 5 inverted by `α`, with `H = C(α) ∩ C(k)` of `HN` type, the order of `C(t) ∩ C(k)` for an involution `t ∈ C(k)` is `5 · |C_H(t)|`. -/
theorem cent_inf_five_card {G : Type} [Group G] [Finite G] {k α t : G} (hk : orderOf k = 5)
    (hα : α * k * α⁻¹ = k⁻¹)
    (hHI : HNInvolutions (centralizer ({α} : Set G) ⊓ centralizer ({k} : Set G)))
    (hCk : Nat.card ↥(centralizer ({k} : Set G)) ≤
      5 * Nat.card ↥(centralizer ({α} : Set G) ⊓ centralizer ({k} : Set G)))
    (ht : orderOf t = 2) (htk : t * k = k * t) :
    Nat.card ↥(centralizer ({t} : Set G) ⊓ centralizer ({k} : Set G)) = 5 * 177408000 ∨
      Nat.card ↥(centralizer ({t} : Set G) ⊓ centralizer ({k} : Set G)) = 5 * 3686400 := by
  set H : Subgroup G := centralizer ({α} : Set G) ⊓ centralizer ({k} : Set G) with hH
  have hHα : H ≤ centralizer ({α} : Set G) := inf_le_left
  have hHk : H ≤ centralizer ({k} : Set G) := inf_le_right
  have hkC : k ∈ centralizer ({k} : Set G) := mem_centralizer_singleton_iff.2 rfl
  have hall := eq_prod_of_card_le Nat.prime_five (by norm_num) hk hα hHα hkC hHk hCk
  have htC : t ∈ centralizer ({k} : Set G) := mem_centralizer_singleton_iff.2 htk
  have htH : t ∈ H := by
    obtain ⟨i, h, hh, hx⟩ := hall t htC
    exact mem_of_orderOf_two (hHk := hHk) Nat.prime_five (by norm_num) hk hα hHα
      ⟨(i : ℤ), h, hh, by rw [hx, zpow_natCast]⟩ ht
  have hlow := mul_card_le_cent_inf Nat.prime_five (by norm_num) hk hα hHα hHk htH
  -- upper bound
  have hup : Nat.card ↥(centralizer ({t} : Set G) ⊓ centralizer ({k} : Set G)) ≤
      5 * Nat.card ↥(H ⊓ centralizer ({t} : Set G)) := by
    let f : Fin 5 × ↥(H ⊓ centralizer ({t} : Set G)) →
        ↥(centralizer ({t} : Set G) ⊓ centralizer ({k} : Set G)) := fun x =>
      ⟨k ^ (x.1 : ℕ) * (x.2 : G), by
        have hx2 := x.2.2
        have h1 : (x.2 : G) ∈ centralizer ({t} : Set G) := hx2.2
        have h2 : (x.2 : G) ∈ centralizer ({k} : Set G) := hHk hx2.1
        have hkt : k ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.2 htk.symm
        exact ⟨(centralizer ({t} : Set G)).mul_mem ((centralizer ({t} : Set G)).pow_mem hkt _) h1,
          (centralizer ({k} : Set G)).mul_mem ((centralizer ({k} : Set G)).pow_mem hkC _) h2⟩⟩
    have hf : Function.Surjective f := by
      rintro ⟨x, hxt, hxk⟩
      obtain ⟨i, h, hh, hx⟩ := hall x hxk
      have hkt : k ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.2 htk.symm
      have hht : h ∈ centralizer ({t} : Set G) := by
        have : h = (k ^ i)⁻¹ * x := by rw [hx]; group
        rw [this]
        exact (centralizer ({t} : Set G)).mul_mem
          ((centralizer ({t} : Set G)).inv_mem ((centralizer ({t} : Set G)).pow_mem hkt _)) hxt
      refine ⟨(⟨i % 5, Nat.mod_lt _ (by norm_num)⟩, ⟨h, hh, hht⟩), ?_⟩
      apply Subtype.ext
      show k ^ (i % 5) * h = x
      rw [← hk, pow_mod_orderOf, hx]
    have := Nat.card_le_card_of_surjective f hf
    rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 5), Fintype.card_fin] at this
  have heq : Nat.card ↥(centralizer ({t} : Set G) ⊓ centralizer ({k} : Set G)) =
      5 * Nat.card ↥(H ⊓ centralizer ({t} : Set G)) := le_antisymm hup hlow
  rw [heq]
  rcases hHI.cases t htH ht with h | h
  · left; rw [h]
  · right; rw [h]

end CFSG.LeanEval.Ore.M.L5B
