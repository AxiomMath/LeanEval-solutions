module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedWord
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.WordsElimAux

/-! # Substitution of a word for a (negative) letter, and the colour-type bookkeeping
(NS12 Claim 1: elimination step)

`Word.substNeg w n W` replaces every negative letter named `n` by a copy of `W` (twisted by the
twist of the letter).  If `W` has the value `(a n)⁻¹` this does not change the value of `w`.
Besides the value we track the letter counts and the coloured letters, and prove the purely
list-theoretic core of NS12 Claim 1: substituting for a letter of colour `i` a block whose colour
type is a subsequence of `(i+1,…,m-1,0,…,i-1)` enlarges `L_n` to `L_{n+1}`. -/

@[expose] public section

namespace NikolovSegal.KeyThm.QSS

universe u v

open NikolovSegal.RelComm
open scoped Classical

/-- Replace every negative letter named `n` of `w` by `W` (twisted by the letter's twist). -/
noncomputable def Word.substNeg {N : Type u} {Θ : Type v} [Group Θ] (w : Word N Θ) (n : N)
    (W : Word N Θ) : Word N Θ :=
  w.flatMap fun l => if l.nm = n ∧ l.neg = true then W.map (Letter.twist l.tw) else [l]

theorem Word.substNeg_cons {N : Type u} {Θ : Type v} [Group Θ] (l : Letter N Θ) (w W : Word N Θ)
    (n : N) : Word.substNeg (l :: w) n W =
      (if l.nm = n ∧ l.neg = true then W.map (Letter.twist l.tw) else [l]) ++ Word.substNeg w n W := by
  simp [Word.substNeg]

theorem Word.substNeg_append {N : Type u} {Θ : Type v} [Group Θ] (w₁ w₂ W : Word N Θ)
    (n : N) : Word.substNeg (w₁ ++ w₂) n W = Word.substNeg w₁ n W ++ Word.substNeg w₂ n W := by
  simp [Word.substNeg]

theorem Word.substNeg_of_free {N : Type u} {Θ : Type v} [Group Θ] (w W : Word N Θ)
    (n : N) (h : ∀ l ∈ w, ¬ (l.nm = n ∧ l.neg = true)) : Word.substNeg w n W = w := by
  induction w with
  | nil => simp [Word.substNeg]
  | cons l w ih =>
    rw [Word.substNeg_cons, if_neg (h l (by simp)), ih fun l' hl' => h l' (by simp [hl'])]
    rfl

section Value

variable {N : Type u} {Θ : Type v} {G : Type*} [Group Θ] [Group G] [MulDistribMulAction Θ G]

/-- Substituting a word of value `(a n)⁻¹` for the negative letters named `n` does not change
the value. -/
theorem Word.ev_substNeg (a : N → G) (w : Word N Θ) (n : N) (W : Word N Θ)
    (hW : Word.ev a W = (a n)⁻¹) : Word.ev a (w.substNeg n W) = Word.ev a w := by
  induction w with
  | nil => simp [Word.substNeg]
  | cons l w ih =>
    have e := Word.substNeg_cons l w W n
    rw [e, Word.ev_append, ih, Word.ev_cons]
    by_cases h : l.nm = n ∧ l.neg = true
    · rw [if_pos h, Word.ev_map_twist, hW]
      obtain ⟨h1, h2⟩ := h
      simp [Letter.ev, h1, h2, smul_inv']
    · rw [if_neg h]; simp [Word.ev]

end Value

section Count

variable {Var : Type u} {P : Type v} {Θ : Type*} [Group Θ]

/-- Counting after a substitution: if `w` contains no positive and exactly one negative letter
named `n`, and `W` has no letter named `n`, then letter counts add up. -/
theorem Word.cnt_substNeg_aux (w W : Word (Var ⊕ P) Θ) (n : Var ⊕ P)
    (hW : ∀ b, W.cnt n b = 0) (m : Var ⊕ P) (b : Bool) :
    (w.substNeg n W).cnt m b =
      (if m = n ∧ b = true then 0 else w.cnt m b) + w.cnt n true * W.cnt m b := by
  induction w with
  | nil => simp [Word.substNeg, Word.cnt]
  | cons l w ih =>
    have e := Word.substNeg_cons l w W n
    rw [e, cnt_append_eq, ih, cnt_cons_eq, cnt_cons_eq]
    by_cases h : l.nm = n ∧ l.neg = true
    · rw [if_pos h, cnt_map_twist]
      obtain ⟨h1, h2⟩ := h
      subst h1
      by_cases hm : m = l.nm ∧ b = true
      · obtain ⟨rfl, rfl⟩ := hm
        have := hW true
        simp [this, h2]
      · have : ¬ (l.nm = m ∧ l.neg = b) := by
          rintro ⟨r1, r2⟩; exact hm ⟨r1.symm, by rw [← r2, h2]⟩
        simp only [if_neg hm, if_neg this]
        simp [h2]
        ring
    · rw [if_neg h]
      have hc : ¬ (l.nm = n ∧ l.neg = true) := h
      simp only [Word.cnt, List.countP_cons, List.countP_nil] at *
      by_cases hm : m = n ∧ b = true
      · obtain ⟨rfl, rfl⟩ := hm
        have : ¬ (l.nm = m ∧ l.neg = true) := h
        simp [this, hc] at *
      · simp only [if_neg hm]
        simp [hc]
        split_ifs <;> simp_all <;> ring

theorem Word.cnt_substNeg (w W : Word (Var ⊕ P) Θ) (n : Var ⊕ P)
    (h0 : w.cnt n false = 0) (h1 : w.cnt n true = 1) (hW : ∀ b, W.cnt n b = 0)
    (m : Var ⊕ P) (b : Bool) :
    (w.substNeg n W).cnt m b = (if m = n ∧ b = true then 0 else w.cnt m b) + W.cnt m b := by
  rw [Word.cnt_substNeg_aux w W n hW, h1, one_mul]

/-- If `w` has exactly one letter named `n` (negative), then `w = X ++ ℓ :: Y` with `X, Y` free of
`n` and `w.substNeg n W = X ++ W.twist ℓ.tw ++ Y`. -/
theorem Word.exists_split_substNeg (w W : Word (Var ⊕ P) Θ) (n : Var ⊕ P)
    (h0 : w.cnt n false = 0) (h1 : w.cnt n true = 1) :
    ∃ (X Y : Word (Var ⊕ P) Θ) (tw : Θ), w = X ++ ⟨n, true, tw⟩ :: Y ∧
      w.substNeg n W = X ++ W.map (Letter.twist tw) ++ Y := by
  have hpos : 0 < w.cnt n true := by omega
  obtain ⟨l, hl, hl'⟩ := List.countP_pos_iff.mp hpos
  simp only [decide_eq_true_eq] at hl'
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hl
  obtain ⟨l1, l2⟩ := hl'
  have hl0 : l = ⟨n, true, l.tw⟩ := by cases l; simp_all
  have hc1 := h1
  have hc0 := h0
  rw [hXY, cnt_append_eq, cnt_cons_eq] at hc1
  rw [hXY, cnt_append_eq, cnt_cons_eq] at hc0
  simp only [l1, l2, and_self, if_true] at hc1
  have hX : ∀ l ∈ X, ¬ (l.nm = n ∧ l.neg = true) := by
    intro l' hl' ⟨a, b⟩
    have : 0 < Word.cnt X n true := List.countP_pos_iff.mpr ⟨l', hl', by simp [a, b]⟩
    omega
  have hY : ∀ l ∈ Y, ¬ (l.nm = n ∧ l.neg = true) := by
    intro l' hl' ⟨a, b⟩
    have : 0 < Word.cnt Y n true := List.countP_pos_iff.mpr ⟨l', hl', by simp [a, b]⟩
    omega
  refine ⟨X, Y, l.tw, by rw [hXY, hl0], ?_⟩
  rw [hXY, hl0, Word.substNeg_append, Word.substNeg_cons, if_pos ⟨rfl, rfl⟩,
    Word.substNeg_of_free X W n hX, Word.substNeg_of_free Y W n hY]
  simp

end Count

section Colour

variable {Var : Type u} {P : Type v} {Θ : Type*} [Group Θ]

theorem colLetters_append (χ : Var → Option ℕ) (w₁ w₂ : Word (Var ⊕ P) Θ) :
    colLetters χ (w₁ ++ w₂) = colLetters χ w₁ ++ colLetters χ w₂ := by
  simp [colLetters]

theorem colLetters_twist (χ : Var → Option ℕ) (θ : Θ) (w : Word (Var ⊕ P) Θ) :
    colLetters χ (w.map (Letter.twist θ)) = colLetters χ w := by
  unfold colLetters
  rw [List.filterMap_map]
  congr 1

end Colour


section Rename

variable {N N' : Type u} {Θ : Type v}

/-- Rename the letters of a word along `φ : N' → N`. -/
def Letter.rename (φ : N' → N) (l : Letter N' Θ) : Letter N Θ := ⟨φ l.nm, l.neg, l.tw⟩

theorem Word.exists_rename (φ : N' → N) (w : Word N Θ) (h : ∀ l ∈ w, l.nm ∈ Set.range φ) :
    ∃ w' : Word N' Θ, w'.map (Letter.rename φ) = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons l w ih =>
    obtain ⟨w', hw'⟩ := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    obtain ⟨n, hn⟩ := h l (List.mem_cons_self ..)
    exact ⟨⟨n, l.neg, l.tw⟩ :: w', by simp [Letter.rename, hn, hw']⟩

theorem Word.ev_rename {G : Type*} [Group Θ] [Group G] [MulDistribMulAction Θ G] (φ : N' → N)
    (a : N → G) (w : Word N' Θ) :
    Word.ev a (w.map (Letter.rename φ)) = Word.ev (a ∘ φ) w := by
  unfold Word.ev
  rw [List.map_map]
  congr 1

theorem Word.cnt_rename {Var Var' P P' : Type u} (φ : Var' ⊕ P' → Var ⊕ P)
    (hφ : Function.Injective φ) (w : Word (Var' ⊕ P') Θ) (n : Var' ⊕ P')
    (b : Bool) : Word.cnt (w.map (Letter.rename φ)) (φ n) b = Word.cnt w n b := by
  simp only [Word.cnt, List.countP_map]
  refine List.countP_congr fun l _ => ?_
  by_cases h1 : l.nm = n <;> by_cases h2 : l.neg = b <;>
    simp [Function.comp_def, Letter.rename, hφ.eq_iff, h1, h2]

theorem Word.occ_rename (φ : N' → N) (hφ : Function.Injective φ) (w : Word N' Θ) (n : N') :
    (∃ l ∈ w.map (Letter.rename φ), l.nm = φ n) ↔ ∃ l ∈ w, l.nm = n := by
  simp [Letter.rename, hφ.eq_iff]

theorem colLetters_rename {Var Var' P P' : Type u} (f : Var' → Var) (g : P' → P)
    (χ : Var → Option ℕ) (w : Word (Var' ⊕ P') Θ) :
    RelComm.colLetters χ (w.map (Letter.rename (Sum.map f g))) = RelComm.colLetters (χ ∘ f) w := by
  unfold RelComm.colLetters
  rw [List.filterMap_map]
  congr 1
  funext l
  rcases l with ⟨_ | _, _, _⟩ <;> simp [Letter.rename]

end Rename

end NikolovSegal.KeyThm.QSS

namespace NikolovSegal.RelComm

open KeyThm KeyThm.QSS
open scoped Classical

/-! ### Pure list lemmas about `contractNeg` and `seqL` -/

/-- `(i+1,…,m-1,0,…,i-1)`. -/
def rotSeq (m i : ℕ) : List ℕ := List.range' (i + 1) (m - i - 1) ++ List.range i

theorem contractNeg_cons (x : ℕ × Bool) (rest : List (ℕ × Bool)) :
    contractNeg (x :: rest) =
      (if x.2 = true ∧ rest.head? = some x then [] else [x.1]) ++ contractNeg rest := rfl

theorem contractNeg_append_sublist (A B : List (ℕ × Bool)) :
    (contractNeg (A ++ B)).Sublist (contractNeg A ++ contractNeg B) := by
  induction A with
  | nil => simp [contractNeg]
  | cons x A ih =>
    cases A with
    | nil =>
      rw [List.singleton_append, contractNeg_cons, contractNeg_cons]
      simp only [List.head?_nil, reduceCtorEq, and_false, if_false, contractNeg,
        List.append_nil, List.singleton_append]
      split_ifs <;> simp
    | cons a A' =>
      have hh : (a :: A' ++ B).head? = (a :: A').head? := rfl
      rw [List.cons_append, contractNeg_cons x (a :: A' ++ B), contractNeg_cons x (a :: A'), hh,
        List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl _) ih

/-- A concatenation of blocks each of whose contracted type is at most its colour. -/
theorem contractNeg_flatMap_sublist (cs : List ℕ) (f : ℕ → List (ℕ × Bool))
    (hf : ∀ c, (contractNeg (f c)).Sublist [c]) :
    (contractNeg (cs.flatMap f)).Sublist cs := by
  induction cs with
  | nil => simp [contractNeg]
  | cons c cs ih =>
    rw [List.flatMap_cons]
    exact (contractNeg_append_sublist _ _).trans (List.Sublist.append (hf c) ih)

theorem contractNeg_append_cons (x : ℕ × Bool) : ∀ X : List (ℕ × Bool), ∃ U : List ℕ,
    contractNeg (X ++ [x]) = U ++ [x.1] ∧ ∀ T : List (ℕ × Bool), contractNeg (X ++ x :: T) =
      U ++ ((if x.2 = true ∧ T.head? = some x then [] else [x.1]) ++ contractNeg T) := by
  intro X
  induction X with
  | nil =>
    refine ⟨[], ?_, fun T => ?_⟩
    · rw [List.nil_append, contractNeg_cons]; simp [contractNeg]
    · rw [List.nil_append, contractNeg_cons]; rfl
  | cons y X ih =>
    obtain ⟨U, h1, h2⟩ := ih
    have hh : ∀ T : List (ℕ × Bool), (X ++ x :: T).head? = (X ++ [x]).head? := by
      intro T; cases X <;> simp
    refine ⟨(if y.2 = true ∧ (X ++ [x]).head? = some y then [] else [y.1]) ++ U, ?_, fun T => ?_⟩
    · rw [List.cons_append, contractNeg_cons, h1, List.append_assoc]
    · rw [List.cons_append, contractNeg_cons, h2, hh, List.append_assoc]

theorem contractNeg_sublist_append_singleton (x : ℕ × Bool) : ∀ X : List (ℕ × Bool),
    (contractNeg X).Sublist (contractNeg (X ++ [x])) := by
  intro X
  induction X with
  | nil => simp [contractNeg]
  | cons y X ih =>
    cases X with
    | nil =>
      have h0 : contractNeg [y] = [y.1] := by simp [contractNeg]
      rw [List.singleton_append, contractNeg_cons y [x], h0]
      have hx : contractNeg [x] = [x.1] := by simp [contractNeg]
      rw [hx]
      by_cases h : y.2 = true ∧ [x].head? = some y
      · rw [if_pos h]
        have : x = y := by simpa using h.2
        subst this
        simp
      · rw [if_neg h]
        exact List.sublist_append_left _ _
    | cons a X' =>
      have hh : (a :: X' ++ [x]).head? = (a :: X').head? := rfl
      rw [List.cons_append, contractNeg_cons y (a :: X' ++ [x]), contractNeg_cons y (a :: X'), hh]
      exact List.Sublist.append (List.Sublist.refl _) ih

theorem contractNeg_head_eq (x : ℕ × Bool) : ∀ Y : List (ℕ × Bool), Y.head? = some x →
    ∃ c : List ℕ, contractNeg Y = x.1 :: c := by
  intro Y
  induction Y with
  | nil => simp
  | cons y Y ih =>
    intro h
    simp only [List.head?_cons, Option.some_inj] at h
    subst h
    by_cases hc : y.2 = true ∧ Y.head? = some y
    · obtain ⟨c, hc'⟩ := ih hc.2
      exact ⟨c, by simp only [contractNeg, hc, and_self, if_true, List.nil_append, hc']⟩
    · exact ⟨contractNeg Y, by rw [contractNeg_cons, if_neg hc]; rfl⟩

theorem range_eq_split (m i : ℕ) (hi : i < m) :
    List.range m = List.range i ++ i :: List.range' (i + 1) (m - i - 1) := by
  rw [List.range_eq_range', List.range_eq_range']
  have : List.range' i (m - i) = i :: List.range' (i + 1) (m - i - 1) := by
    conv_lhs => rw [show m - i = (m - i - 1) + 1 from by omega]
    rw [List.range'_succ]
  rw [← this]
  have h2 : List.range' 0 i ++ List.range' (0 + i) (m - i) = List.range' 0 (i + (m - i)) :=
    List.range'_append_1
  simp only [zero_add, Nat.add_sub_cancel' hi.le] at h2
  exact h2.symm

theorem sublist_range_split (m i : ℕ) (U1 s : List ℕ) (h : (U1 ++ i :: s).Sublist (List.range m)) :
    U1.Sublist (List.range i) ∧ s.Sublist (List.range' (i + 1) (m - i - 1)) := by
  have hp := (List.pairwise_lt_range (n := m)).sublist h
  rw [List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨hU, ⟨hs, hs'⟩, hx⟩ := hp
  have hsub := h.subset
  have hmem : ∀ x ∈ U1 ++ i :: s, x < m := fun x hx => List.mem_range.1 (hsub hx)
  constructor
  · have hU1 : U1 ⊆ List.range i := fun u hu =>
      List.mem_range.2 (hx u hu i (List.mem_cons_self ..))
    exact List.sublist_of_subperm_of_pairwise (r := (· < ·))
      (List.Nodup.subperm (hU.imp (fun h => h.ne)) hU1) hU List.pairwise_lt_range
  · have hs1 : s ⊆ List.range' (i + 1) (m - i - 1) := fun u hu => by
      rw [List.mem_range'_1]
      have := hmem u (by simp [hu])
      have := hs u hu
      omega
    exact List.sublist_of_subperm_of_pairwise (r := (· < ·))
      (List.Nodup.subperm (hs'.imp (fun h => h.ne)) hs1) hs'
      (List.pairwise_lt_range' _ Nat.one_pos)

/-- Inserting a full cycle around an occurrence of `i`. -/
theorem sublist_seqL_insert (m i : ℕ) (hi : i < m) (n : ℕ) :
    ∀ U1 U2 : List ℕ, (U1 ++ i :: U2).Sublist (seqL m n) →
      (U1 ++ i :: (rotSeq m i ++ i :: U2)).Sublist (seqL m (n + 1)) := by
  have hseq : ∀ k, seqL m (k + 1) = List.range m ++ seqL m k := by
    intro k; simp [seqL, List.replicate_succ]
  induction n with
  | zero => intro U1 U2 h; simp [seqL] at h
  | succ n ih =>
    intro U1 U2 h
    rw [hseq n] at h
    rw [hseq (n + 1)]
    obtain ⟨r1, r2, he, h1, h2⟩ := List.sublist_append_iff.mp h
    rcases List.append_eq_append_iff.mp he with ⟨a', hr1, hrest⟩ | ⟨c', hU1, hr2⟩
    · cases a' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hr1 hrest
        subst hr1 hrest
        exact List.Sublist.append h1 (ih [] U2 (by simpa using h2))
      | cons b s =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        subst hr1
        obtain ⟨hA, hB⟩ := sublist_range_split m i U1 s h1
        have e : U1 ++ i :: (rotSeq m i ++ i :: (s ++ r2)) =
            (U1 ++ i :: List.range' (i + 1) (m - i - 1)) ++
              ((List.range i ++ i :: s) ++ r2) := by simp [rotSeq]
        rw [e]
        refine List.Sublist.append ?_ (List.Sublist.append ?_ h2)
        · rw [range_eq_split m i hi]
          exact List.Sublist.append hA (List.Sublist.refl _)
        · rw [range_eq_split m i hi]
          exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons₂ _ (by
            simpa using hB))
    · subst hU1
      rw [hr2] at h2
      have := List.Sublist.append h1 (ih c' U2 h2)
      simpa [List.append_assoc] using this

/-- **NS12 Claim 1, inductive step** (list form).  Replacing a negative letter of colour `i < m`
by a block whose contracted colour type is a subsequence of `(i+1,…,m-1,0,…,i-1)` turns a
subsequence of `L_n` into a subsequence of `L_{n+1}`. -/
theorem contractNeg_subst_sublist (m n i : ℕ) (hi : i < m) (X Y Zc : List (ℕ × Bool))
    (hZ : (contractNeg Zc).Sublist (rotSeq m i))
    (h : (contractNeg (X ++ (i, true) :: Y)).Sublist (seqL m n)) :
    (contractNeg (X ++ Zc ++ Y)).Sublist (seqL m (n + 1)) := by
  obtain ⟨U, h1, h2⟩ := contractNeg_append_cons (i, true) X
  have hS := contractNeg_sublist_append_singleton (i, true) X
  rw [h1] at hS
  have hmain : (contractNeg (X ++ Zc ++ Y)).Sublist
      (contractNeg X ++ (rotSeq m i ++ contractNeg Y)) := by
    rw [List.append_assoc]
    refine (contractNeg_append_sublist _ _).trans (List.Sublist.append (List.Sublist.refl _) ?_)
    exact (contractNeg_append_sublist _ _).trans (List.Sublist.append hZ (List.Sublist.refl _))
  rw [h2] at h
  by_cases hY : Y.head? = some (i, true)
  · obtain ⟨c', hc'⟩ := contractNeg_head_eq _ Y hY
    simp only [hY, and_self, if_true, List.nil_append, hc'] at h
    have hK := sublist_seqL_insert m i hi n U c' h
    refine hmain.trans (List.Sublist.trans ?_ hK)
    rw [hc']
    have e : U ++ i :: (rotSeq m i ++ i :: c') = (U ++ [i]) ++ (rotSeq m i ++ i :: c') := by simp
    rw [e]
    exact List.Sublist.append hS (List.Sublist.refl _)
  · simp only [hY, and_false, if_false, List.singleton_append] at h
    have hK := sublist_seqL_insert m i hi n U (contractNeg Y) h
    refine hmain.trans (List.Sublist.trans ?_ hK)
    have e : U ++ i :: (rotSeq m i ++ i :: contractNeg Y) =
        (U ++ [i]) ++ (rotSeq m i ++ i :: contractNeg Y) := by simp
    rw [e]
    exact List.Sublist.append hS (List.Sublist.append (List.Sublist.refl _)
      (List.sublist_cons_self _ _))

end NikolovSegal.RelComm
