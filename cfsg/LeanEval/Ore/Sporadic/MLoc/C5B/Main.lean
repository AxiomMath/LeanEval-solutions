module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Heis4

/-!
# Generic lower bound for `|⟨a, b⟩ ⊔ N|` from an orbit–stabiliser chain on `Q/Z`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

variable {G : Type*} [Group G]

/-- Main lower bound on `|G|` from Heisenberg data `D` and the chain certificate. -/
theorem card_lower [Finite G] (D : HeisData G)
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b : G) (A B : List (List ℕ)) (ca cb : Fin 6 → ℕ)
    (ha : ∀ i, a * D.q i * a⁻¹ = D.z ^ ca i * Pp D.q (Amat A i))
    (hb : ∀ i, b * D.q i * b⁻¹ = D.z ^ cb i * Pp D.q (Amat B i))
    (N : Subgroup G) (hN : ∀ n ∈ N, ∀ v, n • pt D v = pt D v)
    (lvls : List Level) (hc : chainCheck [mv A, mv B] lvls = true) :
    (lvls.map (fun lv => lv.T.length)).prod * Nat.card N ≤
      Nat.card ↥(Subgroup.closure ({a, b} : Set G) ⊔ N) := by
  set S : Subgroup G := Subgroup.closure ({a, b} : Set G) ⊔ N with hS
  have haS : a ∈ S := Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
  have hbS : b ∈ S := Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
  have hNS : N ≤ S := le_sup_right
  have hal : ∀ g ∈ [a, b], g ∈ S := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    exacts [haS, hbS]
  have hgood : Good [mv A, mv B] := by
    intro f hf v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact norm_mv _ _
  have hrep : ∀ i, Rep (pt D) ([a, b].getD i 1) ([mv A, mv B].getD i id) := by
    intro i
    match i with
    | 0 => exact rep_gen D a A ca ha
    | 1 => exact rep_gen D b B cb hb
    | n + 2 =>
      intro v
      simp [List.getD_eq_getElem?_getD]
  exact chain_ge N (pt D) hN lvls S [a, b] hNS
    (chainCheck_sound N (pt D) (pt_inj D hω) lvls S [a, b] [mv A, mv B] hal hgood hrep hc)

end CFSG.LeanEval.Ore.M.C5B
