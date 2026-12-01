module

public import LeanEval.Ore.Sporadic.BD.Inputs
public import LeanEval.Ore.Sporadic.BD.Two
public import LeanEval.Ore.Sporadic.BD.ZBClass
public import LeanEval.Ore.Sporadic.BD.P7Inputs
public import LeanEval.Ore.Sporadic.B.P7.D1
public import LeanEval.Ore.Sporadic.LyR3.StrongReal

/-!
# Baby Monster: `HOdd 7 T7`

Pure 7-elements (order 7 only, by `no_order_49_B`; inverted by a conjugator since 7A is rational),
2B-rooted elements (`C(zB) = KB`, `hKB_all`), and the rest via `hodd7_B_of_D4` and `H_P7D4_xSeven`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- 2B-rooted elements are commutators (as `two_B_root` in `Main.lean`, without importing it). -/
theorem two_B_root' {g : B} (k : ℕ) (h : IsConj (g ^ k) zB) : g ∈ commutatorSet B :=
  mem_commutatorSet_of_pow_conj hzB
    (fun g hg => Sporadic.B.Extra.hKB_all hrep ⟨g, hg⟩) k h

/-- The element `xSeven` of `B` has order 7. -/
theorem xSeven_order : orderOf BSeven.xSeven = 7 :=
  orderOf_eq_prime BSeven.bSevenElem_parts.x_pow BSeven.bSevenElem_parts.x_ne

/-- every element of `⟨xSeven⟩` is a commutator (7A is rational) -/
theorem zpowers_xSeven_commutator : ∀ x ∈ Subgroup.zpowers BSeven.xSeven, x ∈ commutatorSet B := by
  have h7 := xSeven_order
  obtain ⟨c, hc⟩ := isConj_iff.1 (bSeven_isConj (s := BSeven.xSeven)
    (t := BSeven.xSeven⁻¹) h7 (by rw [orderOf_inv, h7]))
  exact LyR3.zpowers_subset_commutatorSet c _ hc (by rw [h7]; decide)

/-- **`HOdd 7 T7`** -/
theorem hodd_7_proved : HOdd 7 T7 := by
  intro t ht hto g hg hgt hq
  have ht' : t = BSeven.xSeven := Set.mem_singleton_iff.1 (T7_eq ▸ ht)
  subst ht'
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  by_cases hpure : ∃ k, orderOf g = 7 ^ k
  · obtain ⟨k, hk⟩ := hpure
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · have hg1 : g = 1 := orderOf_eq_one_iff.1 (by simpa using hk)
        subst hg1
        exact ⟨1, 1, commutatorElement_one_left 1⟩
      · have hle : Subgroup.zpowers BSeven.xSeven ≤ Subgroup.zpowers g :=
          (Subgroup.zpowers_le).2 hgt
        have heq : Subgroup.zpowers BSeven.xSeven = Subgroup.zpowers g := by
          refine Subgroup.eq_of_le_of_card_ge hle ?_
          rw [Nat.card_zpowers, Nat.card_zpowers, hk, hto]; simp
        have hgm : g ∈ Subgroup.zpowers BSeven.xSeven := by
          rw [heq]; exact Subgroup.mem_zpowers g
        exact zpowers_xSeven_commutator g hgm
    · exfalso
      have hd : 7 ^ (k - 2) ∣ orderOf g := by rw [hk]; exact pow_dvd_pow 7 (by omega)
      refine P7.no_order_49_B (g ^ 7 ^ (k - 2)) ?_
      rw [orderOf_pow_of_dvd (pow_ne_zero _ (by norm_num)) hd, hk]
      rw [Nat.pow_div (show k - 2 ≤ k by omega) (by norm_num : 0 < 7), show k - (k - 2) = 2 by omega]
  · by_cases h2B : orderOf g % 2 = 0 ∧ IsConj (g ^ (orderOf g / 2)) zB
    · exact two_B_root' _ h2B.2
    · exact P7.hodd7_B_of_D4 _ zB hto (fun v hv => isConj_zB_of_babyInv_one hv)
        H_P7D4_xSeven g hg ⟨hgt, hq, hpure, fun h => by_contra fun h' => h2B ⟨h, not_not.1 h'⟩⟩

end CFSG.LeanEval.Ore.BD
