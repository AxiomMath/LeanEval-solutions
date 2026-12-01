module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Act

/-!
# Lower bound for a centraliser from two commuting words
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

variable {G : Type*} [Group G] (D : HeisData G)

/-- Lower bound for the order of `⟨a, b⟩` from matrix-action witnesses `Act` for `a`, `b` and a passing `chainCheck`. -/
theorem card_lower_act [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b : G) (A B : List (List ℕ)) (ha : Act D a A) (hb : Act D b B)
    (lvls : List Level) (hc : chainCheck [mv A, mv B] lvls = true) :
    (lvls.map (fun lv => lv.T.length)).prod * 5 ≤
      Nat.card ↥(Subgroup.closure ({a, b} : Set G) ⊔ Subgroup.zpowers D.z) := by
  obtain ⟨ca, ha'⟩ := conj_of_Act D ha
  obtain ⟨cb, hb'⟩ := conj_of_Act D hb
  exact lb_abz D hω a b A B ca cb ha' hb' lvls hc

/-- Lower bound for the order of the centraliser of `v`, from `Act` witnesses of two elements commuting with `v` and a verified chain. -/
theorem lb_centralizer [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b v : G) (A B : List (List ℕ)) (ha : Act D a A) (hb : Act D b B)
    (hva : a * v = v * a) (hvb : b * v = v * b)
    (lvls : List Level) (hc : chainCheck [mv A, mv B] lvls = true) :
    (lvls.map (fun lv => lv.T.length)).prod * 5 ≤ Nat.card (Subgroup.centralizer ({v} : Set G)) := by
  refine (card_lower_act D hω a b A B ha hb lvls hc).trans (Subgroup.card_le_of_le ?_)
  refine sup_le ?_ ?_
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact Subgroup.mem_centralizer_iff.2 (by rintro h rfl; exact hva.symm)
    · exact Subgroup.mem_centralizer_iff.2 (by rintro h rfl; exact hvb.symm)
  · rw [Subgroup.zpowers_le]
    exact Subgroup.mem_centralizer_iff.2 (by rintro h rfl; exact D.hzc h)

/-- centraliser bound for two words `W1`, `W2` in `a, b` -/
theorem lb_centralizer_words [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b v : G) (MA MAi MB MBi : List (List ℕ))
    (ha : Act D a MA) (hb : Act D b MB) (hai : mmul MAi MA = idM) (hbi : mmul MBi MB = idM)
    (W1 W2 : List ℕ)
    (hv1 : wordElt a b W1 * v = v * wordElt a b W1) (hv2 : wordElt a b W2 * v = v * wordElt a b W2)
    (lvls : List Level)
    (hc : chainCheck [mv (wordMat MA MAi MB MBi W1), mv (wordMat MA MAi MB MBi W2)] lvls = true) :
    (lvls.map (fun lv => lv.T.length)).prod * 5 ≤ Nat.card (Subgroup.centralizer ({v} : Set G)) :=
  lb_centralizer D hω _ _ v _ _ (Act_word D a b MA MAi MB MBi ha hb hai hbi W1)
    (Act_word D a b MA MAi MB MBi ha hb hai hbi W2) hv1 hv2 lvls hc

/-- any subgroup containing `a, b, z` has order at least `∏|T|·5` -/
theorem lb_subgroup [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b : G) (A B : List (List ℕ)) (ha : Act D a A) (hb : Act D b B)
    (K : Subgroup G) (hKa : a ∈ K) (hKb : b ∈ K) (hKz : D.z ∈ K)
    (lvls : List Level) (hc : chainCheck [mv A, mv B] lvls = true) :
    (lvls.map (fun lv => lv.T.length)).prod * 5 ≤ Nat.card K := by
  refine (card_lower_act D hω a b A B ha hb lvls hc).trans (Subgroup.card_le_of_le ?_)
  refine sup_le ?_ ?_
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    exacts [hKa, hKb]
  · rwa [Subgroup.zpowers_le]

/-- word version: `a', b'` words in `a, b` -/
theorem lb_subgroup_words [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b : G) (MA MAi MB MBi : List (List ℕ))
    (ha : Act D a MA) (hb : Act D b MB) (hai : mmul MAi MA = idM) (hbi : mmul MBi MB = idM)
    (W1 W2 : List ℕ) (K : Subgroup G)
    (hK1 : wordElt a b W1 ∈ K) (hK2 : wordElt a b W2 ∈ K) (hKz : D.z ∈ K)
    (lvls : List Level)
    (hc : chainCheck [mv (wordMat MA MAi MB MBi W1), mv (wordMat MA MAi MB MBi W2)] lvls = true) :
    (lvls.map (fun lv => lv.T.length)).prod * 5 ≤ Nat.card K :=
  lb_subgroup D hω _ _ _ _ (Act_word D a b MA MAi MB MBi ha hb hai hbi W1)
    (Act_word D a b MA MAi MB MBi ha hb hai hbi W2) K hK1 hK2 hKz lvls hc

end CFSG.LeanEval.Ore.M.C5B
