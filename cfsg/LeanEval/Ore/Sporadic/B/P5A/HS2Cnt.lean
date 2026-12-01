module

public import CFSG.RankThree.Native.ChainCentralizer

/-!
# Counting variant of the chain centraliser search (`cntTail`)

`ptailOK` of `ChainCentralizer.lean` certifies that all centralising elements of the chain group lie in an
explicit list `E`.  For large centralisers the leaf test `E.any` is quadratic; here the search *counts*
the surviving commuting leaves and `|C_Q(X)| ≤ cntTail …`.
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.RankThree.Native CFSG.Certificates CFSG.Certificates.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Co2.Native CFSG.Certificates.ChainArrays

/-- Count of the commuting leaves of the pruned search through the chain levels. -/
@[expose] def cntTail (n : ℕ) (L : Array Level) (base : Array ℕ) (x : Array ℕ)
    (xs : Array (Array ℕ)) (rels : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → Array ℕ → ℕ
  | 0, _, acc => if commA n acc x then 1 else 0
  | fuel + 1, i, acc => ((List.range (L[i]!).pts.size).map fun k =>
      if relOK base xs rels i acc (L[i]!).pts[k]! then
        cntTail n L base x xs rels fuel (i + 1) (compA n acc (L[i]!).tr[k]!) else 0).sum

variable {n : ℕ} {Q : RawSchreierDatum n} {O S : Array (Array ℕ)} {base : Array ℕ}
  {W : Array (List ℤ)} {chunks : ℕ}

section Facts

variable (hA : ChainArrays Q O S base W) (hF : ChainCheckFacts n O S base W chunks)
  (hQ : ValidSchreier Q)
include hA hF hQ

open Classical in
theorem cntTail_spec {x : Array ℕ} {X : Equiv.Perm (Fin n)} (hx : Rep n x X)
    {xs : Array (Array ℕ)} (hxs : ∀ e < xs.size, Rep n xs[e]! (X ^ e))
    {rels : List (ℕ × ℕ × ℕ)}
    (hrels : ∀ r ∈ rels, r.2.2 < xs.size ∧ r.1 < base.size ∧ r.2.1 < base.size ∧
      (xs[r.2.2]!)[base[r.1]!]! = base[r.2.1]!) :
    ∀ fuel i, i + fuel = Q.baseCount → ∀ (acc : Array ℕ) (A : Equiv.Perm (Fin n)), Rep n acc A →
      (Finset.univ.filter fun h : Equiv.Perm (Fin n) =>
        h ∈ Q.levelSubgroup i ∧ A * h * X = X * (A * h)).card ≤
        cntTail n (rawLevels n S base) base x xs rels fuel i acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi acc A hacc
    rw [Nat.add_zero] at hi
    subst hi
    simp only [cntTail]
    by_cases hc : commA n acc x = true
    · rw [if_pos hc]
      refine le_trans (Finset.card_le_card (t := {1}) ?_) (by simp)
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      have := hh.1
      rw [Q.levelSubgroup_terminal_eq_bot hQ, Subgroup.mem_bot] at this
      simp [this]
    · rw [if_neg hc]
      have : (Finset.univ.filter fun h : Equiv.Perm (Fin n) =>
          h ∈ Q.levelSubgroup Q.baseCount ∧ A * h * X = X * (A * h)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun h _ hh => ?_
        have h1 := hh.1
        rw [Q.levelSubgroup_terminal_eq_bot hQ, Subgroup.mem_bot] at h1
        subst h1
        rw [mul_one] at hh
        exact hc ((commA_iff hacc hx).2 hh.2)
      rw [this]; simp
  | succ fuel ih =>
    intro i hi acc A hacc
    have hib : i < Q.baseCount := by omega
    set Sz := (rawLevels n S base)[i]!.pts.size with hSz
    -- the children
    let T : ℕ → Equiv.Perm (Fin n) := fun k => levT n S base i k
    let Sk : ℕ → Finset (Equiv.Perm (Fin n)) := fun k =>
      Finset.univ.filter fun h' : Equiv.Perm (Fin n) =>
        h' ∈ Q.levelSubgroup (i + 1) ∧ (A * T k) * h' * X = X * ((A * T k) * h')
    have hsub : (Finset.univ.filter fun h : Equiv.Perm (Fin n) =>
        h ∈ Q.levelSubgroup i ∧ A * h * X = X * (A * h)) ⊆
        ((List.range Sz).filter fun k =>
          relOK base xs rels i acc (rawLevels n S base)[i]!.pts[k]!).toFinset.biUnion
          (fun k => (Sk k).image (fun h' => T k * h')) := by
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      obtain ⟨hh1, hcomm⟩ := hh
      obtain ⟨k, hk, hpt, hk'⟩ := exists_levT_inv_mul_mem hA hF hQ hib hh1
      rw [Finset.mem_biUnion]
      refine ⟨k, ?_, ?_⟩
      · rw [List.mem_toFinset, List.mem_filter]
        refine ⟨List.mem_range.2 hk, ?_⟩
        -- relOK
        have hbase : ∀ m (hm : m < Q.baseCount), ((Q.base.get ⟨m, hm⟩ : Fin n) : ℕ) = base[m]! :=
          fun m hm => hA.base_val ⟨m, hm⟩
        have hcX : Commute (A * h) X := hcomm
        have himg : ∀ m (hm : m ≤ i), relImg base i acc (rawLevels n S base)[i]!.pts[k]! m =
            ((A * h) (Q.base.get ⟨m, by omega⟩) : ℕ) := by
          intro m hm
          rcases Nat.lt_or_eq_of_le hm with hlt | rfl
          · rw [relImg, ite_eq_left hlt, ← hbase m (by omega), hacc, Equiv.Perm.mul_apply,
              Q.levelSubgroup_fixes_base_index i h hh1 ⟨m, by omega⟩ hlt]
          · rw [relImg, ite_eq_right (lt_irrefl _), show ((rawLevels n S base)[m]!).pts[k]! =
              (lev n S base m).pts[k]! from rfl, hpt, hacc, Equiv.Perm.mul_apply]
        rw [relOK, List.all_eq_true]
        intro r hr
        obtain ⟨he, hl, hl', hrx⟩ := hrels r hr
        rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
        by_cases hmax : max r.1 r.2.1 = i
        · right
          have hl1 : r.1 ≤ i := hmax ▸ le_max_left _ _
          have hl2 : r.2.1 ≤ i := hmax ▸ le_max_right _ _
          have hbs := hA.base_size
          have hXe : (X ^ r.2.2) (Q.base.get ⟨r.1, by omega⟩) = Q.base.get ⟨r.2.1, by omega⟩ := by
            apply Fin.ext
            rw [← hxs r.2.2 he, hbase r.1 (by omega), hbase r.2.1 (by omega), hrx]
          rw [himg r.2.1 hl2, himg r.1 hl1, hxs r.2.2 he, ← hXe]
          congr 1
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, (hcX.pow_right r.2.2).eq]
        · exact Or.inl hmax
      · refine Finset.mem_image.2 ⟨(T k)⁻¹ * h, ?_, by simp [T]⟩
        simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hk', ?_⟩
        have e : A * T k * ((T k)⁻¹ * h) = A * h := by group
        rw [e]; exact hcomm
    refine le_trans (Finset.card_le_card hsub) ?_
    refine le_trans Finset.card_biUnion_le ?_
    simp only [cntTail]
    -- sum over the filtered range ≤ sum over the range of conditional counts
    have hsum : ∀ (l : List ℕ), l.Nodup → (∀ k ∈ l, k < Sz) →
        (∑ k ∈ (l.filter fun k => relOK base xs rels i acc (rawLevels n S base)[i]!.pts[k]!).toFinset,
          ((Sk k).image (fun h' => T k * h')).card) ≤
        ((l.map fun k => if relOK base xs rels i acc (rawLevels n S base)[i]!.pts[k]! then
          cntTail n (rawLevels n S base) base x xs rels fuel (i + 1)
            (compA n acc (rawLevels n S base)[i]!.tr[k]!) else 0).sum) := by
      intro l hl hlt
      induction l with
      | nil => simp
      | cons a l ihl =>
        have hl' := List.nodup_cons.1 hl
        have haSz : a < Sz := hlt a List.mem_cons_self
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hr : relOK base xs rels i acc (rawLevels n S base)[i]!.pts[a]! = true
        · simp only [hr, if_true, List.toFinset_cons]
          rw [Finset.sum_insert (fun h => hl'.1 (List.mem_of_mem_filter (List.mem_toFinset.1 h)))]
          refine Nat.add_le_add ?_ (ihl hl'.2 (fun k hk => hlt k (List.mem_cons_of_mem _ hk)))
          refine le_trans Finset.card_image_le ?_
          have hrep : Rep n (compA n acc ((rawLevels n S base)[i]!).tr[a]!) (A * T a) :=
            rep_compA hacc (hA.rep_levT hF hib haSz)
          exact ih (i + 1) (by omega) _ _ hrep
        · simp only [hr, Bool.false_eq_true, if_false, zero_add]
          exact ihl hl'.2 (fun k hk => hlt k (List.mem_cons_of_mem _ hk))
    exact hsum (List.range Sz) (List.nodup_range) (fun k hk => List.mem_range.1 hk)

open Classical in
theorem card_cent_inf_original_le {x : Array ℕ} {X : Equiv.Perm (Fin n)} (hx : Rep n x X)
    {xs : Array (Array ℕ)} (hxs : ∀ e < xs.size, Rep n xs[e]! (X ^ e))
    {rels : List (ℕ × ℕ × ℕ)}
    (hrels : ∀ r ∈ rels, r.2.2 < xs.size ∧ r.1 < base.size ∧ r.2.1 < base.size ∧
      (xs[r.2.2]!)[base[r.1]!]! = base[r.2.1]!) :
    Nat.card (Subgroup.centralizer {X} ⊓ Q.originalSubgroup : Subgroup (Equiv.Perm (Fin n))) ≤
      cntTail n (rawLevels n S base) base x xs rels Q.baseCount 0 (idA n) := by
  have h := cntTail_spec hA hF hQ hx hxs hrels Q.baseCount 0 (by omega) (idA n) 1 rep_idA
  have hset : ((Subgroup.centralizer {X} ⊓ Q.originalSubgroup : Subgroup (Equiv.Perm (Fin n))) :
      Set (Equiv.Perm (Fin n))) = ↑(Finset.univ.filter fun h : Equiv.Perm (Fin n) =>
        h ∈ Q.levelSubgroup 0 ∧ 1 * h * X = X * (1 * h)) := by
    ext g
    simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_setOf_eq, Q.levelSubgroup_zero_eq_original hQ, one_mul,
      Subgroup.mem_centralizer_singleton_iff, and_comm]
  calc Nat.card (Subgroup.centralizer {X} ⊓ Q.originalSubgroup : Subgroup (Equiv.Perm (Fin n)))
      = ((Subgroup.centralizer {X} ⊓ Q.originalSubgroup : Subgroup (Equiv.Perm (Fin n))) :
          Set (Equiv.Perm (Fin n))).ncard := (Nat.card_coe_set_eq _).symm
    _ = (Finset.univ.filter fun h : Equiv.Perm (Fin n) =>
          h ∈ Q.levelSubgroup 0 ∧ 1 * h * X = X * (1 * h)).card := by rw [hset, Set.ncard_coe_finset]
    _ ≤ _ := h

end Facts

end CFSG.LeanEval.Ore.P5A
