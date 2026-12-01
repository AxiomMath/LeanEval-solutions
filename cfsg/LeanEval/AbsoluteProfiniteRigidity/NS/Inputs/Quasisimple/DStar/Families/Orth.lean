module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Gen2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeC.Catalog
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.Odd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.PlusFinal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.MinusFinal
import CFSG.LocalAnalysis.EvenSmallLie.CatalogOrdersLie
import CFSG.LieType.Steinberg.CentralExt.GriessAllModels

/-!
# `δ*`: the leaves for the tags `PSp`, `POmegaOdd`, `POmegaPlus`, `POmegaMinus` (node `qs-dstar-asm`)

Wired from the field-level leaves `typeC_leaf`, `typeBO_leaf`, `typePlus_leaf`, `typeMinus_leaf`.
The `ℤ/4` case of `PΩ⁻` (n odd, q ≡ 3 mod 4) is `typeMinus_gap` (two commutators).
-/

public section

namespace NikolovSegal.Quasisimple.DStarFam

universe u

open Subgroup NikolovSegal.KeyThm CFSG.Assembly.LowTwoRank CFSG.Open
open CFSG.EvenSmallLie.CatalogOrders (lieOrd card_eq_lieOrd_of_classical)
open scoped commutatorElement

theorem centralCommGen_two_of_gen2 {S : Type u} [Group S]
    (h : NikolovSegal.Quasisimple.DStar.CentralGen2 S) : CentralCommGen 2 S := by
  obtain ⟨a, b, c, d, h1, h2, hg⟩ := h
  refine ⟨![a, c], ![b, d], fun i => ?_, ?_⟩
  · fin_cases i <;> simpa [commutatorElement_def] using ‹_›
  · refine hg.trans (Subgroup.closure_mono ?_)
    rintro _ (rfl | rfl)
    · exact ⟨0, by simp [commutatorElement_def]⟩
    · exact ⟨1, by simp [commutatorElement_def]⟩

theorem tagLeaf_PSp : TagLeaf.{u} .PSp := by
  refine ⟨1, lieOrd .PSp 2 3 + lieOrd .PSp 3 2, fun X _ n p f hm S _ _ hq e hN => ?_⟩
  have hm1 := hm.1
  obtain ⟨hp, hf, hn2, hn22⟩ := hm1
  obtain ⟨-, hcl | ⟨h0, -⟩⟩ := id hm
  swap
  · omega
  have hcard := card_eq_lieOrd_of_classical ⟨hm.1, hcl.2⟩
  obtain ⟨-, K, _, _, hK, ⟨eX⟩⟩ := hcl
  have hQ2 : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hn22' : ¬ (n = 2 ∧ p ^ f = 2) := fun h => hn22 (Prod.ext h.1 h.2)
  have hg : DStar.TypeC.CGood n (Nat.card K) := by
    by_contra hbad
    unfold DStar.TypeC.CGood at hbad
    rw [hK] at hbad
    have h23 : p ^ f = 2 ∨ p ^ f = 3 := by omega
    rw [hcard] at hN
    rcases h23 with h | h
    · have : n = 3 := by
        by_contra hn3
        exact hbad ⟨hn2, Or.inr (Or.inr (Or.inr ⟨h, by omega⟩))⟩
      subst this
      rw [h] at hN
      omega
    · have : n = 2 := by
        by_contra hn3
        exact hbad ⟨hn2, Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))⟩
      subst this
      rw [h] at hN
      omega
  obtain ⟨a, b, h1, h2⟩ := DStar.TypeC.typeC_leaf hg ⟨hq.1⟩ (e.trans eX)
  exact centralCommGen_one_of_zpowers h1 h2

theorem tagLeaf_POmegaOdd : TagLeaf.{u} .POmegaOdd := by
  refine ⟨1, lieOrd .POmegaOdd 3 3, fun X _ n p f hm S _ _ hq e hN => ?_⟩
  have hm1 := hm.1
  obtain ⟨hp, hf, hn3, hp2⟩ := hm1
  obtain ⟨-, hcl | ⟨h0, -⟩⟩ := id hm
  swap
  · omega
  have hcard := card_eq_lieOrd_of_classical ⟨hm.1, hcl.2⟩
  obtain ⟨-, K, _, _, hK, ⟨eX⟩⟩ := hcl
  have h2 : (2 : K) ≠ 0 := fun h0 => by
    have hev := (CFSG.LieType.Steinberg.CentralExt.SpinTorus.two_eq_zero_iff_even_card).1 h0
    rw [hK] at hev
    exact Nat.not_even_iff_odd.2 (Odd.pow (hp.odd_of_ne_two hp2)) hev
  have hQ : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hK' : 5 ≤ Nat.card K ∨ (Nat.card K = 3 ∧ 4 ≤ n) := by
    rw [hK]
    by_contra hbad
    have h3 : p ^ f = 3 := by
      have hodd : Odd (p ^ f) := Odd.pow (hp.odd_of_ne_two hp2)
      obtain ⟨m, hm'⟩ := hodd
      omega
    have : n = 3 := by omega
    subst this
    rw [hcard, h3] at hN
    omega
  obtain ⟨a, b, h1, h2'⟩ := DStar.TypeO.typeBO_leaf h2 hn3 hK' ⟨hq.1⟩ (e.trans eX)
  exact centralCommGen_one_of_zpowers h1 h2'

theorem tagLeaf_POmegaPlus : TagLeaf.{u} .POmegaPlus := by
  refine ⟨2, lieOrd .POmegaPlus 4 2, fun X _ n p f hm S _ _ hq e hN => ?_⟩
  have hm1 := hm.1
  obtain ⟨hp, hf, hn4⟩ := hm1
  obtain ⟨-, hcl | ⟨h0, -⟩⟩ := id hm
  swap
  · omega
  have hcard := card_eq_lieOrd_of_classical ⟨hm.1, hcl.2⟩
  obtain ⟨-, K, _, _, hK, ⟨eX⟩⟩ := hcl
  have hQ : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hg : DStar.TypeO.PGood n (Nat.card K) := by
    by_contra hbad
    unfold DStar.TypeO.PGood at hbad
    rw [hK] at hbad
    have h2 : p ^ f = 2 := by omega
    have : n = 4 := by omega
    subst this
    rw [hcard, h2] at hN
    omega
  refine centralCommGen_two_of_gen2 ?_
  exact DStar.TypeO.typePlus_leaf hg ⟨hq.1⟩ (e.trans eX)

theorem tagLeaf_POmegaMinus : TagLeaf.{u} .POmegaMinus := by
  refine ⟨2, 0, fun X _ n p f hm S _ _ hq e _ => ?_⟩
  have hm1 := hm.1
  obtain ⟨hp, hf, hn4⟩ := hm1
  obtain ⟨-, hcl | ⟨h0, -⟩⟩ := id hm
  swap
  · omega
  obtain ⟨-, K, _, _, hK, b, c, hirr, ⟨eX⟩⟩ := hcl
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hgap : Odd n ∧ (p ^ f) % 4 = 3
  · exact centralCommGen_two_of_gen2
      (DStar.TypeO.typeMinus_gap hirr hn4 hK hgap ⟨hq.1⟩ (e.trans eX))
  · obtain ⟨a, a', h1, h2⟩ : NikolovSegal.Quasisimple.DStar.TypeU.CentralGen S :=
      DStar.TypeO.typeMinus_leaf hirr hn4 hK hgap ⟨hq.1⟩ (e.trans eX)
    exact (centralCommGen_one_of_zpowers h1 h2).mono (by norm_num)

end NikolovSegal.Quasisimple.DStarFam
