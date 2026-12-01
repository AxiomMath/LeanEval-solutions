module

public import LeanEval.Ore.Sporadic.MLoc.L5B.FiveClass
public import LeanEval.Ore.Sporadic.MLoc.L5B.Witness
public import LeanEval.Ore.Sporadic.MLoc.L5B.FiveAPart
public import LeanEval.Ore.Sporadic.M3B.P16.HNK
public import LeanEval.Ore.Sporadic.B.Primes.FiveLift
public import LeanEval.Ore.Sporadic.B.Primes.FiveSylow

/-!
# A lift of `zFive` to `C(tGmat)` is in the class 5B of `Gmat`

`five_lift_conj`: if `y ∈ C(tGmat)` has order 5 and `π5 y ∈ ⟨zFive⟩`, then `y` is conjugate to a power of
`xFiveB`.  No explicit conjugator: if `y` were 5A, then `C(tGmat) ∩ C(y)` has order `5·|C_HN(t')|`, with
5-part at most `5^4`, but `5^5 ∣ |C_B(zFive)|` (`five_pow_five_dvd_card_cent_zFive`) and
`|C_B(π5 y)|` divides `|C(tGmat) ∩ C(y)|`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 4000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.M.L5B

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.Open CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Dickson.I271
  CFSG.HardMathSupport.Dickson.I271.TabMFive

/-- Elements of `ker π5` are central in `C(tGmat)` and square to `1`. -/
theorem π5_ker_data : ∀ k : ↥(cent tGmat), π5 k = 1 →
    (∀ c : ↥(cent tGmat), c * k = k * c) ∧ k ^ 2 = 1 := fun k hk =>
  ⟨fun c => (mem_ker_commute (c := c) hk).symm.eq, sq_eq_one_of_mem_ker hk⟩

/-- a 5A element `y` commuting with `tGmat`: `|C(tGmat) ∩ C(y)| = 5·|C_HN(t')|` -/
theorem fiveA_cent_t_card {y : Gmat} (hy : orderOf y = 5) (hI : InvertedByTwoA y)
    (ht : y * tGmat = tGmat * y) :
    Nat.card ↥(cent tGmat ⊓ Subgroup.centralizer ({y} : Set Gmat)) = 5 * 177408000 ∨
      Nat.card ↥(cent tGmat ⊓ Subgroup.centralizer ({y} : Set Gmat)) = 5 * 3686400 := by
  obtain ⟨α, hα2, hαc, hαy⟩ := hI
  obtain ⟨e⟩ := CFSG.LeanEval.Ore.M3B.P16.hn_iso_Gmat hy hα2 hαc hαy
  have hHI := HNInvolutions.of_equiv e
  have hCk : Nat.card ↥(Subgroup.centralizer ({y} : Set Gmat)) ≤
      5 * Nat.card ↥(Subgroup.centralizer ({α} : Set Gmat) ⊓
        Subgroup.centralizer ({y} : Set Gmat)) := by
    rw [hHI.card]
    exact CFSG.LeanEval.Ore.M3B.P16.centFiveA_Gmat y hy ⟨α, hα2, hαc, hαy⟩
  exact cent_inf_five_card hy hαy hHI hCk orderOf_tGmat ht.symm

/-- **`five_lift_conj_gen`**: for ANY epimorphism `φ : C(tGmat) → B` whose kernel is central of exponent 2
(`π5`, or `BM.πB`), a lift `y` of order 5 of an element of `⟨zFive⟩` is in the class 5B -/
theorem five_lift_conj_gen (φ : ↥(cent tGmat) →* NativeSporadic.B) (hs : Function.Surjective φ)
    (hker : ∀ k : ↥(cent tGmat), φ k = 1 →
      (∀ c : ↥(cent tGmat), c * k = k * c) ∧ k ^ 2 = 1)
    (y : Gmat) (hy : y ∈ cent tGmat) (h5 : orderOf y = 5)
    (hB : φ ⟨y, hy⟩ ∈ Subgroup.zpowers CFSG.Monster.B.Pinned.zFive) :
    ∃ j : ℕ, IsConj y (xFiveB ^ j) := by
  by_cases hI : InvertedByTwoA y
  · exfalso
    have hyc : y * tGmat = tGmat * y := Subgroup.mem_centralizer_singleton_iff.1 hy
    set u : ↥(cent tGmat) := ⟨y, hy⟩ with hu
    have hu5 : u ^ 5 = 1 := by
      apply Subtype.ext
      have : y ^ 5 = 1 := by rw [← h5]; exact pow_orderOf_eq_one y
      exact this
    have d2 := CFSG.LeanEval.Ore.FiveLift.dvd_step2 (cent tGmat) φ hs hker
      (zh := u) rfl hu5
    have d1 := CFSG.LeanEval.Ore.FiveLift.dvd_step1 (cent tGmat) φ u
    have d3 := card_centralizer_subtype (C := cent tGmat) u
    have hle : Subgroup.centralizer ({CFSG.Monster.B.Pinned.zFive} : Set NativeSporadic.B) ≤
        Subgroup.centralizer ({φ u} : Set NativeSporadic.B) := by
      intro g hg
      rw [Subgroup.mem_centralizer_iff] at hg ⊢
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hB
      rw [← hn]
      exact ((Commute.zpow_right (hg _ rfl).symm n).symm).eq
    have d0 := Subgroup.card_dvd_of_le hle
    have hF1 := CFSG.LeanEval.Ore.five_pow_five_dvd_card_cent_zFive
    have hdiv : 5 ^ 5 ∣ Nat.card ↥(cent tGmat ⊓ Subgroup.centralizer ({y} : Set Gmat)) := by
      have := hF1.trans (d0.trans (d2.trans d1))
      rwa [d3] at this
    rcases fiveA_cent_t_card h5 hI hyc with h | h <;> rw [h] at hdiv <;> norm_num at hdiv
  · obtain ⟨j, -, hj⟩ := MonsterFiveB.m5bClass_of_certs y h5 hI
    exact ⟨j, hj⟩

/-- **`five_lift_conj`** for L5B's bridge `π5` -/
theorem five_lift_conj (y : Gmat) (hy : y ∈ cent tGmat) (h5 : orderOf y = 5)
    (hB : π5 ⟨y, hy⟩ ∈ Subgroup.zpowers CFSG.Monster.B.Pinned.zFive) :
    ∃ j : ℕ, IsConj y (xFiveB ^ j) :=
  five_lift_conj_gen π5 π5_surj π5_ker_data y hy h5 hB

end CFSG.LeanEval.Ore.M.L5B
