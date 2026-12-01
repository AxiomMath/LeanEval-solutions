module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeU.Catalog
import CFSG.LocalAnalysis.EvenSmallLie.CatalogOrdersLie
import CFSG.LieType.Steinberg.CentralExt.GriessAllModels

/-!
# `δ*`: the leaf for the tag `PSU` (node `qs-dstar-asm`)

From `DStar.TypeU.typeU_leaf`; the non-`UGood` groups `PSU_4(2)`, `PSU_4(3)`, `PSU_6(2)` are
absorbed in `N` through `lieOrd`.
-/

public section

namespace NikolovSegal.Quasisimple.DStarFam

universe u

open Subgroup NikolovSegal.KeyThm CFSG.Assembly.LowTwoRank
open CFSG.EvenSmallLie.CatalogOrders (lieOrd card_eq_lieOrd_of_classical)

theorem tagLeaf_PSU : TagLeaf.{u} .PSU := by
  refine ⟨1, lieOrd .PSU 4 2 + lieOrd .PSU 4 3 + lieOrd .PSU 6 2, fun X _ n p f hm S _ _ hq e hN => ?_⟩
  have hm1 := hm.1
  obtain ⟨hp, hf, hn3, hn32⟩ := hm1
  obtain ⟨-, hcl | ⟨h0, -⟩⟩ := id hm
  swap
  · omega
  have hcard := card_eq_lieOrd_of_classical ⟨hm.1, hcl.2⟩
  obtain ⟨-, K, _, _, hK, ⟨eX⟩⟩ := hcl
  haveI : Fact p.Prime := ⟨hp⟩
  have hgood : DStar.TypeU.UGood n p f := by
    by_contra hbad
    have hp2 : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    have hcases : (n = 4 ∧ p ^ f = 2) ∨ (n = 4 ∧ p ^ f = 3) ∨ (n = 6 ∧ p ^ f = 2) := by
      unfold DStar.TypeU.UGood at hbad
      by_cases h4 : 4 ≤ p ^ f
      · by_cases hev : Even n
        · exfalso; apply hbad; left; exact ⟨hev, by obtain ⟨k, hk⟩ := hev; omega, h4⟩
        · exfalso; apply hbad; right; left
          exact ⟨hev, hn3, hn32⟩
      · have : p ^ f = 2 ∨ p ^ f = 3 := by omega
        rcases this with h | h
        · obtain ⟨rfl, rfl⟩ := CFSG.LieType.Steinberg.CentralExt.GriessAll.eq_of_pow_eq_prime hp
            Nat.prime_two h
          by_cases hev : Even n
          · obtain ⟨k, hk⟩ := hev
            have : n < 8 := by
              by_contra h8; apply hbad; right; right; right; exact ⟨⟨k, hk⟩, by omega, rfl, rfl⟩
            rcases (show n = 4 ∨ n = 6 by omega) with h4 | h6
            exacts [Or.inl ⟨h4, by norm_num⟩, Or.inr (Or.inr ⟨h6, by norm_num⟩)]
          · exfalso; apply hbad; right; left
            exact ⟨hev, hn3, hn32⟩
        · obtain ⟨rfl, rfl⟩ := CFSG.LieType.Steinberg.CentralExt.GriessAll.eq_of_pow_eq_prime hp
            Nat.prime_three h
          by_cases hev : Even n
          · obtain ⟨k, hk⟩ := hev
            have : n < 6 := by
              by_contra h6; apply hbad; right; right; left; exact ⟨⟨k, hk⟩, by omega, rfl, rfl⟩
            exact Or.inr (Or.inl ⟨by omega, by norm_num⟩)
          · exfalso; apply hbad; right; left
            exact ⟨hev, hn3, hn32⟩
    exfalso
    rw [hcard] at hN
    rcases hcases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] at hN <;> omega
  have hcardK : Nat.card K = (p ^ f) ^ 2 := hK
  haveI := DStar.TypeU.charP_of_card_eq hK hf
  obtain ⟨a, b, h1, h2⟩ := DStar.TypeU.typeU_leaf hK hgood ⟨hq.1⟩ (e.trans eX)
  exact centralCommGen_one_of_zpowers h1 h2

end NikolovSegal.Quasisimple.DStarFam
