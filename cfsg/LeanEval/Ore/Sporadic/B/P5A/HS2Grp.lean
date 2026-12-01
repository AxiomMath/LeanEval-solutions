module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Rep
public import LeanEval.Ore.Sporadic.B.P5A.OuterCover
public import CFSG.RankThree.Native.HSMcLAut

/-!
# `|C_{hs100R}(g)| ≤ 2 |C_{hs100P}(g)|` for outer `g`, and non-conjugacy transfer
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.RankThree.Native

open scoped Classical in
theorem card_cent_R_le {X : Equiv.Perm (Fin 100)} (hR : X ∈ hs100R) (hP : X ∉ hs100P) {c : ℕ}
    (hc : Nat.card (Subgroup.centralizer {X} ⊓ hs100P : Subgroup (Equiv.Perm (Fin 100))) ≤ c)
    (hidx : (hs100P.subgroupOf hs100R).index = 2) :
    Nat.card (Subgroup.centralizer ({(⟨X, hR⟩ : hs100R)} : Set hs100R)) ≤ 2 * c := by
  set G := hs100R
  set H : Subgroup G := hs100P.subgroupOf hs100R with hH
  set g : G := ⟨X, hR⟩ with hg
  have hgH : g ∉ H := by simpa [hH, Subgroup.mem_subgroupOf] using hP
  set Cg := Subgroup.centralizer ({g} : Set G) with hCg
  set K : Subgroup G := Cg ⊓ H with hK
  have hgC : g ∈ Cg := Subgroup.mem_centralizer_singleton_iff.2 rfl
  have hsub : (Cg : Set G) ⊆ (K : Set G) ∪ (fun k => k * g) '' (K : Set G) := by
    intro x hx
    by_cases hxH : x ∈ H
    · exact Or.inl ⟨hx, hxH⟩
    · right
      refine ⟨x * g⁻¹, ⟨Cg.mul_mem hx (Cg.inv_mem hgC), ?_⟩, by simp⟩
      show x * g⁻¹ ∈ H
      rw [Subgroup.mul_mem_iff_of_index_two hidx]
      constructor
      · intro h; exact absurd h hxH
      · intro h; exact absurd (by simpa using h) hgH
  have h1 : Nat.card Cg ≤ 2 * Nat.card K := by
    calc Nat.card Cg = (Cg : Set G).ncard := (Nat.card_coe_set_eq _).symm
      _ ≤ ((K : Set G) ∪ (fun k => k * g) '' (K : Set G)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (K : Set G).ncard + ((fun k => k * g) '' (K : Set G)).ncard := Set.ncard_union_le _ _
      _ = 2 * Nat.card K := by
          rw [Set.ncard_image_of_injective _ (mul_left_injective g)]
          have e : (K : Set G).ncard = Nat.card K := (Nat.card_coe_set_eq (K : Set G)).symm
          omega
  have h2 : Nat.card K ≤ c := by
    refine le_trans ?_ hc
    refine Nat.card_le_card_of_injective
      (fun k => (⟨((k : G) : Equiv.Perm (Fin 100)), ?_⟩ :
        (Subgroup.centralizer {X} ⊓ hs100P : Subgroup (Equiv.Perm (Fin 100))))) ?_
    · refine Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, ?_⟩
      · have := Subgroup.mem_centralizer_singleton_iff.1 k.2.1
        exact congrArg Subtype.val this
      · exact k.2.2
    · intro a b hab
      exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab))
  exact h1.trans (Nat.mul_le_mul_left 2 h2)

theorem nc_R_of_perm {a b : hs100R}
    (h : ∀ c ∈ hs100R, c * (a : Equiv.Perm (Fin 100)) * c⁻¹ ≠ b) :
    ¬ IsConj a b := by
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  exact h c c.2 (by simpa using congrArg Subtype.val hc)

end CFSG.LeanEval.Ore.P5A
