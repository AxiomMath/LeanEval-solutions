module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Asm6

/-!
# C(5B), assembly VII: the core assembly theorem `card_centralizer_of_data`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

/-- Abstract form of `|C_M(5B)| = 5^7·1209600`: `S = C(z)`, `w` an isolated involution of `S`
with `|C_S(w)| ≤ 6048000` (equality from the explicit subgroup `⟨z⟩ × J̃`), `a, b` commuting
involutions of `S` with `|C_S(x)| ≤ 25·|C_S(w) ∩ C_S(x)|` for `x ∈ {a, b, ab}`, and
`O(C_S(w))` central; plus the explicit lower bound `|S| ≥ 5^7·1209600`. -/
theorem card_centralizer_of_data {X : Type} [Group X] [Finite X] (z w a b : X)
    (hwS : w ∈ Subgroup.centralizer ({z} : Set X)) (haS : a ∈ Subgroup.centralizer ({z} : Set X))
    (hbS : b ∈ Subgroup.centralizer ({z} : Set X))
    (hw : w * w = 1) (hw1 : w ≠ 1) (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a)
    (hiso : ∀ g ∈ Subgroup.centralizer ({z} : Set X),
      (g * w * g⁻¹) * w = w * (g * w * g⁻¹) → g * w * g⁻¹ = w)
    (hO : ∀ K : Subgroup X,
      K ≤ Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X) →
      (∀ c ∈ Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X),
        ∀ k ∈ K, c * k * c⁻¹ ∈ K) →
      Odd (Nat.card K) → ∀ k ∈ K, ∀ g ∈ Subgroup.centralizer ({z} : Set X), k * g = g * k)
    (hCw : Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓
      Subgroup.centralizer ({w} : Set X)) ≤ 6048000)
    (hAa : Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({a} : Set X)) ≤
      25 * Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X) ⊓
        Subgroup.centralizer ({a} : Set X)))
    (hAb : Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({b} : Set X)) ≤
      25 * Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X) ⊓
        Subgroup.centralizer ({b} : Set X)))
    (hAab : Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓
        Subgroup.centralizer ({a * b} : Set X)) ≤
      25 * Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X) ⊓
        Subgroup.centralizer ({a * b} : Set X)))
    (hlow : 5 ^ 7 * 1209600 ≤ Nat.card (Subgroup.centralizer ({z} : Set X))) :
    Nat.card (Subgroup.centralizer ({z} : Set X)) = 5 ^ 7 * 1209600 := by
  set S := Subgroup.centralizer ({z} : Set X) with hS
  have hab' : (⟨a, haS⟩ : S) * ⟨b, hbS⟩ = ⟨b, hbS⟩ * ⟨a, haS⟩ := Subtype.ext hab
  have habS : a * b ∈ S := S.mul_mem haS hbS
  have hmain := card_le_of_data (G := S) ⟨w, hwS⟩ ⟨a, haS⟩ ⟨b, hbS⟩ (Subtype.ext hw)
    (fun h => hw1 (congrArg Subtype.val h))
    (fun g hg => by
      have := hiso g.1 g.2 (congrArg Subtype.val hg)
      exact Subtype.ext this)
    (fun K' hK' hKn hKodd k hk g => by
      have hK1 : K'.map S.subtype ≤ S ⊓ Subgroup.centralizer ({w} : Set X) := by
        rintro _ ⟨k', hk', rfl⟩
        refine ⟨k'.2, ?_⟩
        refine Subgroup.mem_centralizer_singleton_iff.2 ?_
        exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 (hK' hk'))
      have hK2 : ∀ c ∈ S ⊓ Subgroup.centralizer ({w} : Set X), ∀ k ∈ K'.map S.subtype,
          c * k * c⁻¹ ∈ K'.map S.subtype := by
        rintro c ⟨hcS, hcw⟩ _ ⟨k', hk', rfl⟩
        have hc' : (⟨c, hcS⟩ : S) ∈ Subgroup.centralizer ({(⟨w, hwS⟩ : S)} : Set S) := by
          refine Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext ?_)
          exact Subgroup.mem_centralizer_singleton_iff.1 hcw
        exact ⟨_, hKn _ hc' k' hk', rfl⟩
      have hK3 : Odd (Nat.card (K'.map S.subtype)) := by
        rw [Subgroup.card_map_of_injective S.subtype_injective]; exact hKodd
      exact Subtype.ext (hO _ hK1 hK2 hK3 k.1 ⟨k, hk, rfl⟩ g.1 g.2))
    (Subtype.ext ha) (Subtype.ext hb) hab'
    (by rw [card_centralizer_sub S a haS, card_centralizer_sub2 S w a hwS haS]; exact hAa)
    (by rw [card_centralizer_sub S b hbS, card_centralizer_sub2 S w b hwS hbS]; exact hAb)
    (by
      have e1 : Nat.card (Subgroup.centralizer ({(⟨a, haS⟩ : S) * ⟨b, hbS⟩} : Set S)) =
          Nat.card ↥(S ⊓ Subgroup.centralizer ({a * b} : Set X)) :=
        card_centralizer_sub S (a * b) habS
      have e2 : Nat.card ↥(Subgroup.centralizer ({(⟨w, hwS⟩ : S)} : Set S) ⊓
          Subgroup.centralizer ({(⟨a, haS⟩ : S) * ⟨b, hbS⟩} : Set S)) =
          Nat.card ↥(S ⊓ Subgroup.centralizer ({w} : Set X) ⊓ Subgroup.centralizer ({a * b} : Set X)) :=
        card_centralizer_sub2 S w (a * b) hwS habS
      rw [e1, e2]; exact hAab)
  rw [card_centralizer_sub S w hwS] at hmain
  refine le_antisymm ?_ hlow
  calc Nat.card S ≤ 5 ^ 6 * Nat.card ↥(S ⊓ Subgroup.centralizer ({w} : Set X)) := hmain
    _ ≤ 5 ^ 6 * 6048000 := Nat.mul_le_mul_left _ hCw
    _ = 5 ^ 7 * 1209600 := by norm_num

end CFSG.LeanEval.Ore.M.C5B
