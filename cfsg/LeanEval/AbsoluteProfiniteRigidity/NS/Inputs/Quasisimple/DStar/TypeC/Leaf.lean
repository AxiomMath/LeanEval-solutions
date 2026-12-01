module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeC.Witness
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeC.Reduce
public import CFSG.LieType.Steinberg.CentralExt.SpThree
public import CFSG.LieType.Steinberg.CentralExt.PSpEvenMultiplier
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.CenterHopf

/-!
# `δ*`, type C: the leaf for `S/Z(S) ≃* PSp_{2n}(K)`  (node `qs-dstar-typeC-leaf`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeC

open CFSG.Open NikolovSegal.Quasisimple.DStar NikolovSegal.Quasisimple.DStar.TypeU
open scoped commutatorElement

universe u

theorem CentralGen.of_subsingleton_center {S : Type*} [Group S]
    (h : Subsingleton (Subgroup.center S)) : CentralGen S := by
  refine ⟨1, 1, by simp, fun x hx => ?_⟩
  have : (⟨x, hx⟩ : Subgroup.center S) = 1 := Subsingleton.elim _ _
  have h1 : x = 1 := congrArg Subtype.val this
  simp [h1]

/-- The range of `(n, |K|)` where the corpus proves the `Sp_{2n}(K)` Hopf multiplier. -/
@[expose] def CGood (n q : ℕ) : Prop :=
  2 ≤ n ∧ (5 ≤ q ∨ q = 4 ∨ (q = 3 ∧ 3 ≤ n) ∨ (q = 2 ∧ 4 ≤ n))

variable {K : Type} [Field K] [Finite K]

theorem typeC_leaf0 {n : ℕ} (hg : CGood n (Nat.card K))
    {S : Type} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* StatedProj (StatedSp n K)) : CentralGen S := by
  obtain ⟨hn, hq⟩ := hg
  by_cases h2 : (2 : K) = 0
  · -- even characteristic: trivial multiplier
    haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    haveI := Fintype.ofFinite K
    obtain ⟨f, hf, hcard⟩ := FiniteField.card K 2
    have hK : Nat.card K = 2 ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hcard
    have hfpos : 1 ≤ (f : ℕ) := f.pos
    have hnf : n ≤ 3 → 2 ≤ (f : ℕ) := by
      intro h3
      rw [hK] at hq
      by_contra hlt
      have : (f : ℕ) = 1 := by omega
      rw [this] at hq
      omega
    obtain ⟨-, ⟨eM⟩⟩ := CFSG.LieType.Steinberg.CentralExt.SpClosed.psp_even_hopfMultiplier
      (K := K) (n := n) hK hfpos hn hnf
    have hdvd := CFSG.AGLEmbedding.card_center_dvd_card_griessHopfMultiplier hperf e
    have hcard1 : Nat.card (griessHopfMultiplier (StatedProj (StatedSp n K))) = 1 := by
      rw [Nat.card_congr eM.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      rw [hK]
      have : Odd (2 ^ (f : ℕ) - 1) := by
        have : 1 ≤ 2 ^ (f : ℕ) := Nat.one_le_two_pow
        exact Nat.Even.sub_odd this (Nat.even_pow.2 ⟨even_two, by omega⟩) odd_one
      exact Nat.coprime_two_left.2 this
    rw [hcard1] at hdvd
    exact CentralGen.of_subsingleton_center (Nat.card_eq_one_iff_unique.1 (Nat.dvd_one.1 hdvd)).1
  · obtain ⟨A, B, hc, hgen⟩ := spWitness n h2 (by omega)
    have hker : (QuotientGroup.mk' (CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spScalars n K)).ker =
        CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spScalars n K := QuotientGroup.ker_mk' _
    have hsec : ∀ (E : Type) [Group E] [Finite E] (π : E →* StatedSp n K), Function.Surjective π →
        π.ker ≤ Subgroup.center E → ∃ s : StatedSp n K →* E, ∀ g, π (s g) = g := by
      intro E _ _ π hπ hcen
      haveI := Fintype.ofFinite K
      have hodd : Fintype.card K % 2 = 1 := by
        have hc : ringChar K ≠ 2 := fun h => h2 (by
          have : ((2 : ℕ) : K) = 0 := by rw [← h]; exact ringChar.Nat.cast_ringChar
          exact_mod_cast this)
        convert FiniteField.odd_card_of_char_ne_two hc
      rw [← Nat.card_eq_fintype_card] at hodd
      rcases hq with h5 | h4 | ⟨h3, hn3⟩ | ⟨h2', -⟩
      · exact CFSG.LieType.Steinberg.CentralExt.SpClosed.sp_exists_section_of_central hn h5 hπ hcen
      · exfalso; omega
      · exact CFSG.LieType.Steinberg.CentralExt.SpThree.sp_three_exists_section_of_central h3 hn3 hπ hcen
      · exfalso; omega
    exact exists_gen_of_cover hperf _ (QuotientGroup.mk'_surjective _)
      (by rw [hker]; exact CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spScalars_le_center)
      hsec e A B hc (by rw [hker]; exact hgen)

end NikolovSegal.Quasisimple.DStar.TypeC
