module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveACover
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveA
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Baby Monster: classification of the order-5 elements (`hT_5`)

Every element of order 5 centralises a 2B involution (corpus `bFiveTwoBCover_holds`, from the Sylow-5 pc
census `PcFive.forall_of_census` with the corpus instance `bFiveRel`), hence is conjugate to a power
`zFive ^ c` or `sFiveA ^ c` with `5 ∤ c` (`exists_conj_pow_zFive_or_sFiveA`).
-/

public section

namespace CFSG.LeanEval.Ore.BFive

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Blueprint.NativeSporadic CFSG.Monster.B.Pinned

/-- classes of elements of order 5: `zFive`, `sFiveA` and their prime-to-5 powers -/
@[expose] noncomputable def T5 : Set B :=
  {y | ∃ c : ℕ, ¬ 5 ∣ c ∧ (y = zFive ^ c ∨ y = sFiveA ^ c)}

theorem hT_5 : ∀ s : B, orderOf s = 5 → ∃ t ∈ T5, IsConj t s := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := bFiveTwoBCover_holds s hs
  obtain ⟨c, hc, g, hg | hg⟩ := exists_conj_pow_zFive_or_sFiveA hs ht hts
  · exact ⟨_, ⟨c, hc, Or.inl rfl⟩, isConj_iff.2 ⟨g, hg⟩⟩
  · exact ⟨_, ⟨c, hc, Or.inr rfl⟩, isConj_iff.2 ⟨g, hg⟩⟩

theorem pow_mem_zpowers_iff {r : B} (hr : r ^ 5 = 1) {c : ℕ} (hc : ¬ 5 ∣ c) {g : B} :
    r ^ c ∈ Subgroup.zpowers g ↔ r ∈ Subgroup.zpowers g := by
  refine ⟨fun h => ?_, fun h => Subgroup.pow_mem _ h c⟩
  have key : ∃ d : ℕ, c * d % 5 = 1 := by
    have : c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
    rcases this with h | h | h | h
    · exact ⟨1, by omega⟩
    · exact ⟨3, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨4, by omega⟩
  obtain ⟨d, hd⟩ := key
  have : r = (r ^ c) ^ d := by
    rw [← pow_mul, ← Nat.div_add_mod (c * d) 5, pow_add, pow_mul, hr, one_pow, one_mul, hd, pow_one]
  rw [this]
  exact Subgroup.pow_mem _ h d

/-- `HOdd 5 T5` follows from the covering at the two representatives (the centraliser of `r ^ c`, `5 ∤ c`,
is that of `r`) -/
theorem hodd5_of_reps
    (H : ∀ t ∈ ({zFive, sFiveA} : Set B), ∀ g ∈ Subgroup.centralizer ({t} : Set B),
      t ∈ Subgroup.zpowers g → (∀ q, q.Prime → q ≠ 2 → q < 5 → ¬ q ∣ orderOf g) →
        g ∈ commutatorSet B) :
    ∀ t ∈ T5, orderOf t = 5 → ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 5 → ¬ q ∣ orderOf g) → g ∈ commutatorSet B := by
  rintro t ⟨c, hc, rfl | rfl⟩ - g hg ht hq
  · have h5 : zFive ^ 5 = 1 := by
      rw [← (CFSG.RankThree.Native.bFiveRel).orderOf_z]; exact pow_orderOf_eq_one _
    rw [centralizer_pow_eq_of_coprime_five h5 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hc).symm] at hg
    exact H _ (Or.inl rfl) g hg ((pow_mem_zpowers_iff h5 hc).1 ht) hq
  · have h5 : sFiveA ^ 5 = 1 := by
      rw [← orderOf_sFiveA]; exact pow_orderOf_eq_one _
    rw [centralizer_pow_eq_of_coprime_five h5 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hc).symm] at hg
    exact H _ (Or.inr rfl) g hg ((pow_mem_zpowers_iff h5 hc).1 ht) hq

end CFSG.LeanEval.Ore.BFive
