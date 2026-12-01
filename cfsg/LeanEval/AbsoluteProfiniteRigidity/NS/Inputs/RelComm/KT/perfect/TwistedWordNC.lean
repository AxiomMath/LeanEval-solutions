module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedWordComb
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.WordsExtract

/-! # A balanced word without crossing chords has many blocks (NS07 Lemma 8.3, first part)

If a balanced word has no two crossing chords (`u v u v`), its cost `Kc` is at least the number
of variables occurring in it.  Hence a balanced word whose colour type is short has two crossing
chords of coloured variables. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

open KeyThm KeyThm.QSS
open scoped Classical

variable {Var : Type u} {P : Type v} {Θ : Type*}

/-- Number of letters of `w` with name `n`. -/
noncomputable def ncnt (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P) : ℕ := w.cnt n false + w.cnt n true

theorem ncnt_cons (l : Letter (Var ⊕ P) Θ) (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P) :
    ncnt (l :: w) n = (if l.nm = n then 1 else 0) + ncnt w n := by
  unfold ncnt
  rw [cnt_cons, cnt_cons]
  cases h : l.neg <;> simp [h] <;> split_ifs <;> omega

theorem ncnt_append (w1 w2 : Word (Var ⊕ P) Θ) (n : Var ⊕ P) :
    ncnt (w1 ++ w2) n = ncnt w1 n + ncnt w2 n := by
  unfold ncnt
  rw [cnt_append, cnt_append]
  omega

theorem ncnt_eq_zero_iff (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P) :
    ncnt w n = 0 ↔ ∀ l ∈ w, l.nm ≠ n := by
  induction w with
  | nil => simp [ncnt, Word.cnt]
  | cons l w ih =>
    rw [ncnt_cons]
    constructor
    · intro h
      have h1 : ¬ l.nm = n := by intro e; simp [e] at h
      have h2 : ncnt w n = 0 := by split_ifs at h <;> omega
      intro l' hl'
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact h1
      · exact ih.1 h2 _ hl'
    · intro h
      have h1 := h l (by simp)
      have h2 := ih.2 (fun l' hl' => h l' (by simp [hl']))
      simp [h1, h2]

theorem cnt_zero_of (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P) (h : ∀ l ∈ w, l.nm ≠ n) (b : Bool) :
    w.cnt n b = 0 := by
  have := (ncnt_eq_zero_iff w n).2 h
  unfold ncnt at this
  cases b <;> omega

theorem ncnt_balanced {w : Word (Var ⊕ P) Θ} (hb : w.Balanced) (j : Var) :
    ncnt w (Sum.inl j) = 0 ∨ ncnt w (Sum.inl j) = 2 := by
  obtain ⟨h1, h2⟩ := hb j
  unfold ncnt; omega

/-- The names of `w` contain a crossing `u v u v` of two different variables. -/
def NCross (w : Word (Var ⊕ P) Θ) : Prop :=
  ∃ u v : Var, u ≠ v ∧
    [Sum.inl u, Sum.inl v, Sum.inl u, Sum.inl v].Sublist (w.map (·.nm))

theorem NCross.of_sublist {w w' : Word (Var ⊕ P) Θ} (h : w.Sublist w') (hc : NCross w) :
    NCross w' := by
  obtain ⟨u, v, huv, hs⟩ := hc
  exact ⟨u, v, huv, hs.trans (h.map _)⟩

theorem split_first {α : Type*} (p : α → Prop) : ∀ (t : List α), (∃ l ∈ t, p l) →
    ∃ B l' E, t = B ++ l' :: E ∧ p l' ∧ ∀ b ∈ B, ¬ p b
  | [], h => by simp at h
  | x :: t, h => by
    by_cases hx : p x
    · exact ⟨[], x, t, rfl, hx, by simp⟩
    · obtain ⟨l, hl, hpl⟩ := h
      have : ∃ l ∈ t, p l := by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact absurd hpl hx
        · exact ⟨l, hl, hpl⟩
      obtain ⟨B, l', E, rfl, hl', hB⟩ := split_first p t this
      refine ⟨x :: B, l', E, rfl, hl', ?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hx
      · exact hB b hb

theorem exists_adjacent : ∀ (n : ℕ) (w : Word (Var ⊕ P) Θ), w.length = n →
    (∀ l ∈ w, ∃ j, l.nm = Sum.inl j) → w.Balanced → ¬ NCross w → w ≠ [] →
    ∃ a b x x', w = a ++ x :: x' :: b ∧ x.nm = x'.nm := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hcol hbal hnc hne
  cases w with
  | nil => exact absurd rfl hne
  | cons l0 t =>
    obtain ⟨j0, hj0⟩ := hcol l0 (by simp)
    have h2 : ncnt (l0 :: t) (Sum.inl j0) = 2 := by
      rcases ncnt_balanced hbal j0 with h | h
      · rw [ncnt_cons] at h; simp [hj0] at h
      · exact h
    rw [ncnt_cons] at h2
    simp only [hj0, if_true] at h2
    have ht : ncnt t (Sum.inl j0) = 1 := by omega
    have hex : ∃ l ∈ t, l.nm = Sum.inl j0 := by
      by_contra hc
      push Not at hc
      have := (ncnt_eq_zero_iff t _).2 hc
      omega
    obtain ⟨B, l', E, rfl, hl', hB⟩ := split_first (fun l : Letter (Var ⊕ P) Θ => l.nm = Sum.inl j0) t hex
    have hB0 : ncnt B (Sum.inl j0) = 0 := (ncnt_eq_zero_iff _ _).2 hB
    have hE0 : ncnt E (Sum.inl j0) = 0 := by
      rw [ncnt_append, ncnt_cons] at ht
      simp only [hl', if_true] at ht
      omega
    have hE : ∀ e ∈ E, e.nm ≠ Sum.inl j0 := (ncnt_eq_zero_iff _ _).1 hE0
    cases B with
    | nil => exact ⟨[], E, l0, l', by simp, by rw [hj0, hl']⟩
    | cons b0 B' =>
      set B := b0 :: B' with hBdef
      have hBne : B ≠ [] := by simp [hBdef]
      -- no chord of `B` closes in `E`
      have hcl : ∀ b ∈ B, ∀ e ∈ E, b.nm ≠ e.nm := by
        intro b hb e he hbe
        obtain ⟨jb, hjb⟩ := hcol b (by simp [hb])
        have hjb0 : jb ≠ j0 := by
          intro h; apply hB b hb; rw [hjb, h]
        apply hnc
        refine ⟨j0, jb, hjb0.symm, ?_⟩
        have s1 : [Sum.inl jb].Sublist (B.map (·.nm)) :=
          List.singleton_sublist.2 (List.mem_map.2 ⟨b, hb, hjb⟩)
        have s2 : [Sum.inl jb].Sublist (E.map (·.nm)) :=
          List.singleton_sublist.2 (List.mem_map.2 ⟨e, he, by rw [← hbe, hjb]⟩)
        have := List.Sublist.cons_cons (Sum.inl j0 : Var ⊕ P)
          (s1.append (List.Sublist.cons_cons (Sum.inl j0 : Var ⊕ P) s2))
        simpa [hj0, hl'] using this
      have hbalB : Word.Balanced B := by
        intro j
        by_cases hj : ∃ b ∈ B, b.nm = Sum.inl j
        · obtain ⟨b, hb, hbj⟩ := hj
          have hjj : j ≠ j0 := by
            intro h; apply hB b hb; rw [hbj, h]
          have hEj : ∀ e ∈ E, e.nm ≠ Sum.inl j := fun e he h => hcl b hb e he (by rw [hbj, h])
          have := hbal j
          simp only [cnt_cons, cnt_append, hj0, hl'] at this
          have e1 := cnt_zero_of E (Sum.inl j) hEj false
          have e2 := cnt_zero_of E (Sum.inl j) hEj true
          have hne' : (Sum.inl j0 : Var ⊕ P) ≠ Sum.inl j := fun h => hjj (Sum.inl.inj h).symm
          simp [hne', e1, e2] at this
          exact this
        · push Not at hj
          have e1 := cnt_zero_of B (Sum.inl j) hj false
          have e2 := cnt_zero_of B (Sum.inl j) hj true
          simp [e1, e2]
      have hsub : B.Sublist (l0 :: (B ++ l' :: E)) :=
        (List.sublist_append_left B _).trans (List.sublist_cons_self l0 _)
      obtain ⟨a, b, x, x', hab, hxx⟩ := ih B.length (by simp at hn ⊢; omega) B rfl
        (fun l hl => hcol l (by simp [hl])) hbalB (fun h => hnc (h.of_sublist hsub)) hBne
      refine ⟨l0 :: a, b ++ l' :: E, x, x', ?_, hxx⟩
      have : B ++ l' :: E = a ++ x :: x' :: (b ++ l' :: E) := by rw [hab]; simp
      simp [this]


theorem colLetters_append (χ : Var → Option ℕ) (w1 w2 : Word (Var ⊕ P) Θ) :
    colLetters χ (w1 ++ w2) = colLetters χ w1 ++ colLetters χ w2 := by
  simp [colLetters, List.filterMap_append]

theorem colLetters_cons_col (χ : Var → Option ℕ) (l : Letter (Var ⊕ P) Θ) (j : Var) (c : ℕ)
    (h : l.nm = Sum.inl j) (hc : χ j = some c) (w : Word (Var ⊕ P) Θ) :
    colLetters χ (l :: w) = (c, l.neg) :: colLetters χ w := by
  simp [colLetters, h, hc]

/-- A balanced word of coloured variables without crossing chords has at least as many blocks as
variables. -/
theorem vars_le_Kc [Finite Var] (χ : Var → Option ℕ) : ∀ (n : ℕ) (w : Word (Var ⊕ P) Θ),
    w.length = n → (∀ l ∈ w, ∃ j c, l.nm = Sum.inl j ∧ χ j = some c) → Word.Balanced w →
    ¬ NCross w → {j : Var | w.Occ j}.ncard ≤ Kc (colLetters χ w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hcol hbal hnc
  by_cases hne : w = []
  · subst hne; simp [Word.Occ]
  obtain ⟨a, b, x, x', rfl, hxx⟩ := exists_adjacent n w hn
    (fun l hl => by obtain ⟨j, c, h, _⟩ := hcol l hl; exact ⟨j, h⟩) hbal hnc hne
  obtain ⟨j, c, hxj, hc⟩ := hcol x (by simp)
  have hx'j : x'.nm = Sum.inl j := by rw [← hxx, hxj]
  have hs : x.neg ≠ x'.neg := by
    intro heq
    obtain ⟨h1, h2⟩ := hbal j
    simp only [cnt_append, cnt_cons, hxj, hx'j] at h1 h2
    cases hx : x.neg <;> simp [hx, ← heq] at h1 h2 heq <;> omega
  have hz : ncnt (a ++ b) (Sum.inl j) = 0 := by
    have h := ncnt_balanced hbal j
    simp only [ncnt_append, ncnt_cons, hxj, hx'j, if_true] at h
    rw [ncnt_append]
    omega
  have hzm := (ncnt_eq_zero_iff _ _).1 hz
  have hbal'' : Word.Balanced (a ++ b) := by
    intro j'
    by_cases hjj : j' = j
    · subst hjj
      have e1 : Word.cnt (a ++ b) (Sum.inl j') false = 0 := cnt_zero_of _ _ hzm _
      have e2 : Word.cnt (a ++ b) (Sum.inl j') true = 0 := cnt_zero_of _ _ hzm _
      simp [e1, e2]
    · have := hbal j'
      have hne' : (Sum.inl j : Var ⊕ P) ≠ Sum.inl j' := fun h => hjj (Sum.inl.inj h).symm
      simp only [cnt_append, cnt_cons, hxj, hx'j, hne', false_and, if_false] at this ⊢
      omega
  have hsub : (a ++ b).Sublist (a ++ x :: x' :: b) :=
    List.Sublist.append (List.Sublist.refl a)
      ((List.sublist_cons_self x' b).trans (List.sublist_cons_self x _))
  have hlen : (a ++ b).length < n := by simp at hn ⊢; omega
  have IH := ih _ hlen (a ++ b) rfl
    (fun l hl => hcol l (by simpa using (hsub.subset hl))) hbal'' (fun h => hnc (h.of_sublist hsub))
  have hocc : {j' : Var | Word.Occ (a ++ x :: x' :: b) j'} = insert j {j' | Word.Occ (a ++ b) j'} := by
    ext j'
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Word.Occ]
    constructor
    · rintro ⟨l, hl, hlj⟩
      simp only [List.mem_append, List.mem_cons] at hl
      rcases hl with hl | rfl | rfl | hl
      · exact Or.inr ⟨l, by simp [hl], hlj⟩
      · left; rw [hxj] at hlj; exact (Sum.inl.inj hlj).symm
      · left; rw [hx'j] at hlj; exact (Sum.inl.inj hlj).symm
      · exact Or.inr ⟨l, by simp [hl], hlj⟩
    · rintro (rfl | ⟨l, hl, hlj⟩)
      · exact ⟨x, by simp, hxj⟩
      · exact ⟨l, by simp only [List.mem_append, List.mem_cons] at hl ⊢; tauto, hlj⟩
  have hnot : j ∉ {j' : Var | Word.Occ (a ++ b) j'} := by
    rintro ⟨l, hl, hlj⟩
    exact hzm l hl hlj
  rw [hocc, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
  have hK := Kc_remove (c, x.neg) (c, x'.neg) rfl hs (colLetters χ a) (colLetters χ b)
  have hc' : χ j = some c := hc
  have e1 : colLetters χ (a ++ x :: x' :: b) =
      colLetters χ a ++ (c, x.neg) :: (c, x'.neg) :: colLetters χ b := by
    rw [colLetters_append, colLetters_cons_col χ x j c hxj hc, colLetters_cons_col χ x' j c hx'j hc]
  rw [e1, ← colLetters_append] at *
  omega


theorem sub_decomp {α β : Type*} (f : α → β) (q : β) :
    ∀ (qs : List β) (L : List α), (q :: qs).Sublist (L.map f) →
      ∃ A l R, L = A ++ l :: R ∧ f l = q ∧ qs.Sublist (R.map f)
  | qs, [], h => by simp at h
  | qs, x :: L, h => by
    rw [List.map_cons] at h
    cases h with
    | cons _ h =>
      obtain ⟨A, l, R, rfl, h1, h2⟩ := sub_decomp f q qs L h
      exact ⟨x :: A, l, R, rfl, h1, h2⟩
    | cons_cons _ h => exact ⟨[], x, L, rfl, rfl, h⟩

theorem cnt_filter_eq (p : Letter (Var ⊕ P) Θ → Bool) (U : Word (Var ⊕ P) Θ) (n : Var ⊕ P)
    (hp : ∀ l, l.nm = n → p l = true) (b : Bool) : Word.cnt (U.filter p) n b = Word.cnt U n b := by
  unfold Word.cnt
  rw [List.countP_filter]
  apply List.countP_congr
  intro l _
  by_cases h : l.nm = n
  · simp [hp l h]
  · simp [h]

theorem colLetters_filter (χ : Var → Option ℕ) (U : Word (Var ⊕ P) Θ) :
    colLetters χ (U.filter fun l => decide (∃ j, l.nm = Sum.inl j ∧ (χ j).isSome)) =
      colLetters χ U := by
  induction U with
  | nil => simp [colLetters]
  | cons l U ih =>
    by_cases h : ∃ j, l.nm = Sum.inl j ∧ (χ j).isSome
    · simp only [List.filter_cons, h, decide_true, if_true]
      obtain ⟨j, hj, hc⟩ := h
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
      rw [colLetters_cons_col χ l j c hj hc, colLetters_cons_col χ l j c hj hc, ih]
    · simp only [List.filter_cons, h, decide_false]
      simp only [Bool.false_eq_true, if_false]
      rw [ih]
      unfold colLetters
      rw [List.filterMap_cons]
      rcases hn : l.nm with j | s
      · have : χ j = none := by
          by_contra hh
          exact h ⟨j, hn, Option.isSome_iff_ne_none.2 hh⟩
        simp [this]
      · simp

/-- **Existence of two crossing chords of coloured variables** in a balanced word with few
blocks. -/
theorem exists_crossing_decomp [Finite Var] (χ : Var → Option ℕ) (U : Word (Var ⊕ P) Θ)
    (hbal : Word.Balanced U)
    (hK : Kc (colLetters χ U) < {j : Var | (χ j).isSome ∧ Word.Occ U j}.ncard) :
    ∃ (u v : Var) (A B C D E : Word (Var ⊕ P) Θ) (l1 l2 l3 l4 : Letter (Var ⊕ P) Θ),
      U = A ++ l1 :: (B ++ l2 :: (C ++ l3 :: (D ++ l4 :: E))) ∧ u ≠ v ∧ (χ u).isSome ∧
        (χ v).isSome ∧ l1.nm = Sum.inl u ∧ l2.nm = Sum.inl v ∧ l3.nm = Sum.inl u ∧
        l4.nm = Sum.inl v := by
  by_contra hcon
  set p : Letter (Var ⊕ P) Θ → Bool := fun l => decide (∃ j, l.nm = Sum.inl j ∧ (χ j).isSome)
    with hp
  set w' := U.filter p with hw'
  have hcolw' : ∀ l ∈ w', ∃ j c, l.nm = Sum.inl j ∧ χ j = some c := by
    intro l hl
    rw [hw', List.mem_filter] at hl
    obtain ⟨j, hj, hc⟩ := of_decide_eq_true hl.2
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
    exact ⟨j, c, hj, hc⟩
  have hbal' : Word.Balanced w' := by
    intro j
    by_cases hj : (χ j).isSome
    · have hpp : ∀ l : Letter (Var ⊕ P) Θ, l.nm = Sum.inl j → p l = true := by
        intro l hl; simp [hp, hl, hj]
      rw [hw', cnt_filter_eq p U _ hpp, cnt_filter_eq p U _ hpp]
      exact hbal j
    · have : ∀ l ∈ w', l.nm ≠ Sum.inl j := by
        intro l hl hlj
        obtain ⟨j', c, hj', hc⟩ := hcolw' l hl
        rw [hj'] at hlj
        have := Sum.inl.inj hlj
        subst this
        simp [hc] at hj
      simp [cnt_zero_of w' _ this]
  have hnc : ¬ NCross w' := by
    rintro ⟨u, v, huv, hs⟩
    have hmem : ∀ x, Sum.inl x ∈ w'.map (·.nm) → (χ x).isSome := by
      intro x hx
      obtain ⟨l, hl, hlx⟩ := List.mem_map.1 hx
      obtain ⟨j, c, hj, hc⟩ := hcolw' l hl
      rw [hj] at hlx
      have := Sum.inl.inj hlx
      subst this
      simp [hc]
    have hu := hmem u (hs.subset (by simp))
    have hv := hmem v (hs.subset (by simp))
    have hs2 : [Sum.inl u, Sum.inl v, Sum.inl u, Sum.inl v].Sublist (U.map (·.nm)) :=
      hs.trans (((List.filter_sublist (p := p)) : w'.Sublist U).map _)
    obtain ⟨A, l1, R1, hU, h1, hs3⟩ := sub_decomp _ _ _ _ hs2
    obtain ⟨B, l2, R2, hR1, h2, hs4⟩ := sub_decomp _ _ _ _ hs3
    obtain ⟨C, l3, R3, hR2, h3, hs5⟩ := sub_decomp _ _ _ _ hs4
    obtain ⟨D, l4, E, hR3, h4, _⟩ := sub_decomp _ _ _ _ hs5
    apply hcon
    refine ⟨u, v, A, B, C, D, E, l1, l2, l3, l4, ?_, huv, hu, hv, h1, h2, h3, h4⟩
    rw [hU, hR1, hR2, hR3]
  have key := vars_le_Kc χ _ w' rfl hcolw' hbal' hnc
  have hcl : colLetters χ w' = colLetters χ U := colLetters_filter χ U
  have hset : {j : Var | Word.Occ w' j} = {j : Var | (χ j).isSome ∧ Word.Occ U j} := by
    ext j
    simp only [Set.mem_setOf_eq, Word.Occ, hw', List.mem_filter, hp]
    constructor
    · rintro ⟨l, ⟨hl, hh⟩, hlj⟩
      obtain ⟨j', hj', hc⟩ := of_decide_eq_true hh
      rw [hlj] at hj'
      have := Sum.inl.inj hj'
      subst this
      exact ⟨hc, l, hl, hlj⟩
    · rintro ⟨hc, l, hl, hlj⟩
      exact ⟨l, ⟨hl, by simp [hlj, hc]⟩, hlj⟩
  rw [hset, hcl] at key
  omega

end NikolovSegal.RelComm
