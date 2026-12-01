module

public import LeanEval.NikolovSegal.Inputs.KeyThm.qss.WordsDefs

/-! # Colour types of words: the cost function `Kc`

`colType χ w` is the sequence `τ(w)` of NS07 §8.  We introduce a cost `Kc` on the sequence
of (colour, sign) pairs such that `τ(w) ≤ L_n` implies `Kc (colLetters χ w) ≤ n`, and prove the
combinatorial properties of `Kc` needed for NS07 Lemma 8.3 (`balance`). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

open KeyThm KeyThm.QSS

/-- The (colour, sign) sequence of the coloured variable letters of `w`. -/
noncomputable def colLetters {Var : Type u} {P : Type v} {Θ : Type*} (χ : Var → Option ℕ)
    (w : Word (Var ⊕ P) Θ) : List (ℕ × Bool) :=
  w.filterMap fun l => match l.nm with
    | Sum.inl j => (χ j).map fun c => (c, l.neg)
    | Sum.inr _ => none

/-- Contract every maximal run of equal negative letters to its last letter and forget signs. -/
def contractNeg : List (ℕ × Bool) → List ℕ
  | [] => []
  | x :: rest => (if x.2 = true ∧ rest.head? = some x then [] else [x.1]) ++ contractNeg rest

/-- The colour type `τ(w)` of NS07 §8. -/
noncomputable def colType {Var : Type u} {P : Type v} {Θ : Type*} (χ : Var → Option ℕ)
    (w : Word (Var ⊕ P) Θ) : List ℕ := contractNeg (colLetters χ w)

/-- `L_n = (0,…,m-1,0,…,m-1,…)` with `n` repetitions of `(0,…,m-1)`. -/
def seqL (m n : ℕ) : List ℕ := (List.replicate n (List.range m)).flatten

/-! ## Descents -/

/-- Number of descents (weak) of `b :: l` relative to the previous element `a`. -/
def dc : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, b :: r => (if b ≤ a then 1 else 0) + dc b r

/-- Number of strictly increasing runs. -/
def ds : List ℕ → ℕ
  | [] => 0
  | a :: r => 1 + dc a r

theorem dc_append_le (X Y : List ℕ) : ∀ a, dc a (X ++ Y) ≤ dc a X + ds Y := by
  induction X with
  | nil =>
    intro a
    cases Y with
    | nil => simp [dc, ds]
    | cons b r => simp only [List.nil_append, dc, ds]; split_ifs <;> omega
  | cons b X ih =>
    intro a
    simp only [List.cons_append, dc]
    have := ih b
    omega

theorem ds_append_le (X Y : List ℕ) : ds (X ++ Y) ≤ ds X + ds Y := by
  cases X with
  | nil => simp [ds]
  | cons a X =>
    have e1 : ds (a :: (X ++ Y)) = 1 + dc a (X ++ Y) := rfl
    have e2 : ds (a :: X) = 1 + dc a X := rfl
    rw [List.cons_append, e1, e2]
    have := dc_append_le X Y a
    omega

theorem dc_eq_zero_of_pairwise : ∀ (l : List ℕ) (a : ℕ), (a :: l).Pairwise (· < ·) → dc a l = 0
  | [], _, _ => rfl
  | b :: r, a, h => by
    rw [List.pairwise_cons] at h
    have hab : a < b := h.1 b (by simp)
    have := dc_eq_zero_of_pairwise r b h.2
    simp [dc, this, not_le.mpr hab]

theorem ds_le_one_of_pairwise (l : List ℕ) (h : l.Pairwise (· < ·)) : ds l ≤ 1 := by
  cases l with
  | nil => simp [ds]
  | cons a r => simp [ds, dc_eq_zero_of_pairwise r a h]

theorem seqL_succ (m n : ℕ) : seqL m (n + 1) = List.range m ++ seqL m n := by
  simp [seqL, List.replicate_succ]

theorem ds_le_of_sublist_seqL (m : ℕ) : ∀ (n : ℕ) (l : List ℕ), l.Sublist (seqL m n) → ds l ≤ n :=
    by
  intro n
  induction n with
  | zero =>
    intro l h
    simp [seqL] at h
    subst h; simp [ds]
  | succ n ih =>
    intro l h
    rw [seqL_succ, List.sublist_append_iff] at h
    obtain ⟨l1, l2, rfl, h1, h2⟩ := h
    have a1 := ds_le_one_of_pairwise l1 ((List.pairwise_lt_range).sublist h1)
    have a2 := ih l2 h2
    have := ds_append_le l1 l2
    omega

/-! ## The cost `Kc` -/

/-- Cost of passing from letter `a` to letter `b`: a (weak) descent, except between equal
negative letters. -/
def cst (a b : ℕ × Bool) : ℕ := if a.2 = true ∧ b = a then 0 else if b.1 ≤ a.1 then 1 else 0

/-- Total cost along `a :: l`. -/
def adjc : ℕ × Bool → List (ℕ × Bool) → ℕ
  | _, [] => 0
  | a, b :: r => cst a b + adjc b r

/-- Number of blocks of a (colour, sign) sequence. -/
def Kc : List (ℕ × Bool) → ℕ
  | [] => 0
  | a :: r => 1 + adjc a r

theorem contractNeg_head : ∀ T : List (ℕ × Bool),
    (contractNeg T).head? = T.head?.map Prod.fst
  | [] => rfl
  | x :: rest => by
    by_cases h : x.2 = true ∧ rest.head? = some x
    · obtain ⟨h1, h2⟩ := h
      have e : contractNeg (x :: rest) = contractNeg rest := by simp [contractNeg, h1, h2]
      rw [e, contractNeg_head rest, h2]; rfl
    · simp [contractNeg, h]

theorem ds_contractNeg : ∀ T : List (ℕ × Bool), ds (contractNeg T) = Kc T
  | [] => rfl
  | [x] => by simp [contractNeg, ds, Kc, adjc, dc]
  | x :: y :: r => by
    have ih := ds_contractNeg (y :: r)
    by_cases h : x.2 = true ∧ y = x
    · have : contractNeg (x :: y :: r) = contractNeg (y :: r) := by
        simp [contractNeg, h.1, h.2]
      rw [this, ih]
      simp [Kc, adjc, cst, h.1, h.2]
    · have hc : contractNeg (x :: y :: r) = x.1 :: contractNeg (y :: r) := by
        have : ¬ (x.2 = true ∧ (y :: r).head? = some x) := fun hh => h ⟨hh.1, Option.some.inj hh.2⟩
        simp [contractNeg, h]
      have hh := contractNeg_head (y :: r)
      obtain ⟨tl, htl⟩ : ∃ tl, contractNeg (y :: r) = y.1 :: tl := by
        cases hx : contractNeg (y :: r) with
        | nil => rw [hx] at hh; simp at hh
        | cons a tl => rw [hx] at hh; simp at hh; exact ⟨tl, by rw [hh]⟩
      rw [htl] at ih
      rw [hc, htl]
      simp only [ds, dc] at ih ⊢
      simp only [Kc, adjc, cst, h, if_false] at ih ⊢
      omega

theorem Kc_le_of_colType {n : ℕ} {T : List (ℕ × Bool)} (m : ℕ)
    (h : (contractNeg T).Sublist (seqL m n)) : Kc T ≤ n := by
  rw [← ds_contractNeg]; exact ds_le_of_sublist_seqL m n _ h


theorem cst_tri (x y z : ℕ × Bool) : cst x z ≤ cst x y + cst y z := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
  cases x2 <;> cases y2 <;> cases z2 <;> simp [cst] <;> split_ifs <;> omega

/-- `a'` is `a` with possibly the sign made negative. -/
def Rel (a' a : ℕ × Bool) : Prop := a'.1 = a.1 ∧ (a'.2 = a.2 ∨ a'.2 = true)

theorem cst_mono {a' a b' b : ℕ × Bool} (ha : Rel a' a) (hb : Rel b' b) : cst a' b' ≤ cst a b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨a1', a2'⟩ := a'; obtain ⟨b1', b2'⟩ := b'
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  simp only at h1 h2 h3 h4
  subst h1 h3
  cases a2 <;> cases b2 <;> cases a2' <;> cases b2' <;> simp_all [cst] <;> split_ifs <;> omega

theorem cst_pair (p z x x' : ℕ × Bool) (h1 : x'.1 = x.1) (h2 : x.2 ≠ x'.2) :
    cst p z ≤ cst p x + cst x' z := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨z1, z2⟩ := z; obtain ⟨x1, x2⟩ := x; obtain ⟨x1', x2'⟩ := x'
  simp only at h1 h2
  subst h1
  cases p2 <;> cases z2 <;> cases x2 <;> cases x2' <;> simp_all [cst] <;> split_ifs <;> omega

theorem cst_pair_self (x x' : ℕ × Bool) (h1 : x'.1 = x.1) (h2 : x.2 ≠ x'.2) : cst x x' = 1 := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨x1', x2'⟩ := x'
  simp only at h1 h2
  subst h1
  cases x2 <;> cases x2' <;> simp_all [cst]

theorem adjc_mono_rel : ∀ {T' T : List (ℕ × Bool)}, List.Forall₂ Rel T' T →
    ∀ {a' a : ℕ × Bool}, Rel a' a → adjc a' T' ≤ adjc a T := by
  intro T' T h
  induction h with
  | nil => intro a' a _; simp [adjc]
  | cons hb _ ih =>
    intro a' a ha
    simp only [adjc]
    have := cst_mono ha hb
    have := ih hb
    omega

theorem Kc_mono_rel {T' T : List (ℕ × Bool)} (h : List.Forall₂ Rel T' T) : Kc T' ≤ Kc T := by
  cases h with
  | nil => simp [Kc]
  | cons ha h =>
    simp only [Kc]
    have := adjc_mono_rel h ha
    omega

theorem adjc_tri : ∀ (T : List (ℕ × Bool)) (a b : ℕ × Bool), adjc a T ≤ cst a b + adjc b T
  | [], a, b => by simp [adjc]
  | c :: r, a, b => by
    simp only [adjc]
    have := cst_tri a b c
    omega

theorem adjc_sublist {T' T : List (ℕ × Bool)} (h : T'.Sublist T) :
    ∀ a, adjc a T' ≤ adjc a T := by
  induction h with
  | slnil => intro a; simp [adjc]
  | @cons l1 l2 b _ ih =>
    intro a
    have := adjc_tri l1 a b
    have := ih b
    simp only [adjc]
    omega
  | cons_cons b _ ih =>
    intro a
    have := ih b
    simp only [adjc]
    omega

theorem Kc_le_cons (b : ℕ × Bool) (T : List (ℕ × Bool)) : Kc T ≤ Kc (b :: T) := by
  cases T with
  | nil => simp [Kc]
  | cons c r => simp only [Kc, adjc]; omega

theorem Kc_sublist {T' T : List (ℕ × Bool)} (h : T'.Sublist T) : Kc T' ≤ Kc T := by
  induction h with
  | slnil => simp [Kc]
  | cons b h ih => exact ih.trans (Kc_le_cons _ _)
  | cons_cons b h ih =>
    simp only [Kc]
    have := adjc_sublist h b
    omega

theorem adjc_append' (X : List (ℕ × Bool)) (p : ℕ × Bool) (Y : List (ℕ × Bool)) :
    ∀ a, adjc a (X ++ p :: Y) = adjc a (X ++ [p]) + adjc p Y := by
  induction X with
  | nil => intro a; simp [adjc]
  | cons b X ih =>
    intro a
    simp only [List.cons_append, adjc, ih b]
    omega

theorem Kc_append' (X : List (ℕ × Bool)) (p : ℕ × Bool) (Y : List (ℕ × Bool)) :
    Kc (X ++ p :: Y) = Kc (X ++ [p]) + adjc p Y := by
  cases X with
  | nil => simp [Kc, adjc]
  | cons a X =>
    simp only [List.cons_append, Kc, adjc_append' X p Y a]
    omega

theorem Kc_four (a b c d e : List (ℕ × Bool)) (p q p' q' : ℕ × Bool) :
    Kc (a ++ p :: (b ++ q :: (c ++ p' :: (d ++ q' :: e)))) =
      Kc (a ++ [p]) + adjc p (b ++ [q]) + adjc q (c ++ [p']) + adjc p' (d ++ [q']) + adjc q' e := by
  rw [Kc_append', adjc_append' b q, adjc_append' c p', adjc_append' d q']
  omega

theorem Kc_swap (a b c d e : List (ℕ × Bool)) (p q : ℕ × Bool) :
    Kc (a ++ p :: (b ++ q :: (c ++ p :: (d ++ q :: e)))) =
      Kc (a ++ p :: (d ++ q :: (c ++ p :: (b ++ q :: e)))) := by
  rw [Kc_four, Kc_four]
  omega

theorem adjc_remove (x x' : ℕ × Bool) (h1 : x'.1 = x.1) (h2 : x.2 ≠ x'.2) (Y : List (ℕ × Bool)) :
    ∀ (X : List (ℕ × Bool)) (p : ℕ × Bool),
      adjc p (X ++ Y) + 1 ≤ adjc p (X ++ x :: x' :: Y) := by
  intro X
  induction X with
  | nil =>
    intro p
    have hx := cst_pair_self x x' h1 h2
    cases Y with
    | nil => simp [adjc, hx]
    | cons z r =>
      have := cst_pair p z x x' h1 h2
      simp only [List.nil_append, adjc, hx]
      omega
  | cons b X ih =>
    intro p
    simp only [List.cons_append, adjc]
    have := ih b
    omega

theorem Kc_remove (x x' : ℕ × Bool) (h1 : x'.1 = x.1) (h2 : x.2 ≠ x'.2) (X Y : List (ℕ × Bool)) :
    Kc (X ++ Y) + 1 ≤ Kc (X ++ x :: x' :: Y) := by
  cases X with
  | nil =>
    have hx := cst_pair_self x x' h1 h2
    cases Y with
    | nil => simp [Kc, adjc, hx]
    | cons z r =>
      simp only [List.nil_append, Kc, adjc, hx]
      omega
  | cons p X =>
    simp only [List.cons_append, Kc]
    have := adjc_remove x x' h1 h2 Y X p
    omega

/-- Reordering of two crossing chords does not increase the cost (NS07 Lemma 8.3). -/
theorem Kc_reorder (a b c d e : List (ℕ × Bool)) (p1 p2 p3 p4 : ℕ × Bool) (h3 : p3.1 = p1.1)
    (h4 : p4.1 = p2.1) :
    Kc (a ++ (p1.1, true) :: (d ++ (p2.1, true) :: (c ++ (p1.1, true) :: (b ++ (p2.1, true) ::
        e)))) ≤
      Kc (a ++ p1 :: (b ++ p2 :: (c ++ p3 :: (d ++ p4 :: e)))) := by
  rw [Kc_swap]
  apply Kc_mono_rel
  have hr : ∀ l : List (ℕ × Bool), List.Forall₂ Rel l l := fun l =>
    List.forall₂_same.2 (fun x _ => ⟨rfl, Or.inl rfl⟩)
  refine List.rel_append (hr a) (List.Forall₂.cons ⟨rfl, Or.inr rfl⟩ (List.rel_append (hr b)
    (List.Forall₂.cons ⟨rfl, Or.inr rfl⟩ (List.rel_append (hr c) (List.Forall₂.cons ⟨h3.symm,
        Or.inr rfl⟩
      (List.rel_append (hr d) (List.Forall₂.cons ⟨h4.symm, Or.inr rfl⟩ (hr e))))))))

end NikolovSegal.RelComm
