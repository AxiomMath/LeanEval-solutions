module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedWordNC
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedWordAlg

/-! # One extraction step on words (NS07 Prop 8.2 for words)

For a word `U = A l₁ B l₂ C l₃ D l₄ E` in which `l₁, l₃` (resp. `l₂, l₄`) are the two occurrences of
a variable `u` (resp. `v`) we have `ev U = T_{φ,θ}(ξ,η) · ev U₁` where `U₁` is `A D C B E` with
the segments twisted. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

open KeyThm KeyThm.QSS
open scoped Classical

variable {S : Type*} [Group S] {Var : Type u} {P : Type v}

/-- Twist all letters of a word by `γ`. -/
def twistW {N : Type*} (γ : MulAut S) (w : Word N (MulAut S)) : Word N (MulAut S) :=
  w.map fun l => { l with tw := γ * l.tw }

@[simp] theorem twistW_nil {N : Type*} (γ : MulAut S) : twistW γ ([] : Word N (MulAut S)) = [] := rfl

@[simp] theorem twistW_append {N : Type*} (γ : MulAut S) (w1 w2 : Word N (MulAut S)) :
    twistW γ (w1 ++ w2) = twistW γ w1 ++ twistW γ w2 := by simp [twistW]

theorem mem_twistW {N : Type*} (γ : MulAut S) (w : Word N (MulAut S)) (l : Letter N (MulAut S))
    (h : l ∈ twistW γ w) : ∃ l' ∈ w, l.nm = l'.nm ∧ l.neg = l'.neg := by
  simp only [twistW, List.mem_map] at h
  obtain ⟨l', hl', rfl⟩ := h
  exact ⟨l', hl', rfl, rfl⟩

theorem cnt_twistW (γ : MulAut S) (w : Word (Var ⊕ P) (MulAut S)) (n : Var ⊕ P) (b : Bool) :
    Word.cnt (twistW γ w) n b = Word.cnt w n b := by
  simp [Word.cnt, twistW, List.countP_map, Function.comp_def]

theorem ncnt_twistW (γ : MulAut S) (w : Word (Var ⊕ P) (MulAut S)) (n : Var ⊕ P) :
    ncnt (twistW γ w) n = ncnt w n := by
  simp [ncnt, cnt_twistW]

theorem colLetters_twistW (χ : Var → Option ℕ) (γ : MulAut S) (w : Word (Var ⊕ P) (MulAut S)) :
    colLetters χ (twistW γ w) = colLetters χ w := by
  simp [colLetters, twistW, List.filterMap_map, Function.comp_def]

theorem ev_twistW {N : Type*} (a : N → S) (γ : MulAut S) (w : Word N (MulAut S)) :
    Word.ev a (twistW γ w) = γ (Word.ev a w) := by
  unfold Word.ev twistW
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, Letter.ev, MulAut.smul_def, MulAut.mul_apply]
  split_ifs <;> simp

theorem ev_append' {N : Type*} (a : N → S) (w1 w2 : Word N (MulAut S)) :
    Word.ev a (w1 ++ w2) = Word.ev a w1 * Word.ev a w2 := by
  simp [Word.ev]

theorem ev_cons' {N : Type*} (a : N → S) (l : Letter N (MulAut S)) (w : Word N (MulAut S)) :
    Word.ev a (l :: w) = Letter.ev a l * Word.ev a w := by
  simp [Word.ev]

theorem letter_ev_pair {N : Type*} (a : N → S) (l l' : Letter N (MulAut S)) (hnm : l'.nm = l.nm)
    (hneg : l'.neg = !l.neg) :
    Letter.ev a l' = ((l'.tw * l.tw⁻¹ : MulAut S) (Letter.ev a l))⁻¹ := by
  unfold Letter.ev
  cases hl : l.neg <;> simp [hneg, hnm, hl, MulAut.smul_def]

/-- The twist data of the first chord. -/
def phiOf (l1 l3 : Letter (Var ⊕ P) (MulAut S)) : MulAut S := l3.tw * l1.tw⁻¹

/-- The word `A D C B E` with twisted segments. -/
def restW (φ θ : MulAut S) (A B C Dm E : Word (Var ⊕ P) (MulAut S)) : Word (Var ⊕ P) (MulAut S) :=
  twistW (θ * φ⁻¹ * θ⁻¹ * φ) A ++ (twistW (θ * φ⁻¹ * θ⁻¹) Dm ++
    (twistW (θ * φ⁻¹) C ++ (twistW θ B ++ E)))

theorem ev_decomp (a : Var ⊕ P → S) (A B C Dm E : Word (Var ⊕ P) (MulAut S))
    (l1 l2 l3 l4 : Letter (Var ⊕ P) (MulAut S)) (h13nm : l3.nm = l1.nm) (h24nm : l4.nm = l2.nm)
    (h13 : l3.neg = !l1.neg) (h24 : l4.neg = !l2.neg) :
    Word.ev a (A ++ l1 :: (B ++ l2 :: (C ++ l3 :: (Dm ++ l4 :: E)))) =
      twistComm (l3.tw * l1.tw⁻¹) (l4.tw * l2.tw⁻¹)
        (tXi (l3.tw * l1.tw⁻¹) (l4.tw * l2.tw⁻¹) (Word.ev a A) (Word.ev a C) (Word.ev a Dm)
          (Letter.ev a l1))
        (tEta (l3.tw * l1.tw⁻¹) (l4.tw * l2.tw⁻¹) (Word.ev a A) (Word.ev a B) (Word.ev a C)
          (Word.ev a Dm) (Letter.ev a l2)) *
      Word.ev a (restW (l3.tw * l1.tw⁻¹) (l4.tw * l2.tw⁻¹) A B C Dm E) := by
  simp only [restW, ev_append', ev_cons', ev_twistW]
  rw [letter_ev_pair a l1 l3 h13nm h13, letter_ev_pair a l2 l4 h24nm h24]
  have := twist_identity (Word.ev a A) (Word.ev a B) (Word.ev a C) (Word.ev a Dm) (Word.ev a E)
    (Letter.ev a l1) (Letter.ev a l2) (l3.tw * l1.tw⁻¹) (l4.tw * l2.tw⁻¹)
  simp only [mul_assoc] at this ⊢
  exact this

/-- The value of a letter as a bijective function of the variable. -/
def zeta (neg : Bool) (t : MulAut S) : S ≃ S :=
  cond neg (t.toEquiv.trans (Equiv.inv S)) t.toEquiv

theorem zeta_apply (neg : Bool) (t : MulAut S) (x : S) :
    zeta neg t x = if neg then (t x)⁻¹ else t x := by
  cases neg <;> rfl

theorem letter_ev_inl (f : Var → S) (κ : P → S) (l : Letter (Var ⊕ P) (MulAut S)) (u : Var)
    (h : l.nm = Sum.inl u) : Letter.ev (Sum.elim f κ) l = zeta l.neg l.tw (f u) := by
  simp [Letter.ev, zeta_apply, h, MulAut.smul_def]


theorem Occ_append (w1 w2 : Word (Var ⊕ P) (MulAut S)) (j : Var) :
    Word.Occ (w1 ++ w2) j ↔ Word.Occ w1 j ∨ Word.Occ w2 j := by
  simp only [Word.Occ, List.mem_append]
  constructor
  · rintro ⟨l, hl | hl, h⟩
    · exact Or.inl ⟨l, hl, h⟩
    · exact Or.inr ⟨l, hl, h⟩
  · rintro (⟨l, hl, h⟩ | ⟨l, hl, h⟩)
    · exact ⟨l, Or.inl hl, h⟩
    · exact ⟨l, Or.inr hl, h⟩

theorem Occ_cons (l : Letter (Var ⊕ P) (MulAut S)) (w : Word (Var ⊕ P) (MulAut S)) (j : Var) :
    Word.Occ (l :: w) j ↔ l.nm = Sum.inl j ∨ Word.Occ w j := by
  simp only [Word.Occ, List.mem_cons]
  constructor
  · rintro ⟨l', rfl | hl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨l', hl, h⟩
  · rintro (h | ⟨l', hl, h⟩)
    · exact ⟨l, Or.inl rfl, h⟩
    · exact ⟨l', Or.inr hl, h⟩

theorem Occ_twistW (γ : MulAut S) (w : Word (Var ⊕ P) (MulAut S)) (j : Var) :
    Word.Occ (twistW γ w) j ↔ Word.Occ w j := by
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨l', hl', h1, _⟩ := mem_twistW γ w l hl
    exact ⟨l', hl', by rw [← h1, h]⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨{ l with tw := γ * l.tw }, List.mem_map_of_mem hl, h⟩

/-- Facts about a decomposition of a balanced word. -/
theorem decomp_facts {U A B C Dm E : Word (Var ⊕ P) (MulAut S)}
    {l1 l2 l3 l4 : Letter (Var ⊕ P) (MulAut S)} {u v : Var} (huv : u ≠ v)
    (hbal : Word.Balanced U) (hU : U = A ++ l1 :: (B ++ l2 :: (C ++ l3 :: (Dm ++ l4 :: E))))
    (h1 : l1.nm = Sum.inl u) (h2 : l2.nm = Sum.inl v) (h3 : l3.nm = Sum.inl u)
    (h4 : l4.nm = Sum.inl v) :
    (∀ l ∈ A ++ (B ++ (C ++ (Dm ++ E))), l.nm ≠ Sum.inl u ∧ l.nm ≠ Sum.inl v) ∧
      l3.neg = !l1.neg ∧ l4.neg = !l2.neg := by
  subst hU
  have hne : (Sum.inl u : Var ⊕ P) ≠ Sum.inl v := fun h => huv (Sum.inl.inj h)
  have hne' : (Sum.inl v : Var ⊕ P) ≠ Sum.inl u := fun h => huv (Sum.inl.inj h).symm
  refine ⟨?_, ?_, ?_⟩
  · have zu : ncnt (A ++ (B ++ (C ++ (Dm ++ E)))) (Sum.inl u) = 0 := by
      have h := ncnt_balanced hbal u
      simp only [ncnt_append, ncnt_cons, h1, h2, h3, h4, hne', if_true, if_false] at h ⊢
      omega
    have zv : ncnt (A ++ (B ++ (C ++ (Dm ++ E)))) (Sum.inl v) = 0 := by
      have h := ncnt_balanced hbal v
      simp only [ncnt_append, ncnt_cons, h1, h2, h3, h4, hne, if_true, if_false] at h ⊢
      omega
    intro l hl
    exact ⟨(ncnt_eq_zero_iff _ _).1 zu l hl, (ncnt_eq_zero_iff _ _).1 zv l hl⟩
  · obtain ⟨b1, b2⟩ := hbal u
    simp only [cnt_append, cnt_cons, h1, h2, h3, h4, hne', Sum.inl.injEq, false_and, and_false,
      if_false, true_and] at b1 b2
    cases hh1 : l1.neg <;> cases hh3 : l3.neg <;> simp [hh1, hh3] at b1 b2 ⊢ <;> omega
  · obtain ⟨b1, b2⟩ := hbal v
    simp only [cnt_append, cnt_cons, h1, h2, h3, h4, hne, Sum.inl.injEq, false_and, and_false,
      if_false, true_and] at b1 b2
    cases hh1 : l2.neg <;> cases hh3 : l4.neg <;> simp [hh1, hh3] at b1 b2 ⊢ <;> omega

theorem restW_balanced {U A B C Dm E : Word (Var ⊕ P) (MulAut S)}
    {l1 l2 l3 l4 : Letter (Var ⊕ P) (MulAut S)} {u v : Var} (φ θ : MulAut S)
    (hbal : Word.Balanced U) (hU : U = A ++ l1 :: (B ++ l2 :: (C ++ l3 :: (Dm ++ l4 :: E))))
    (h1 : l1.nm = Sum.inl u) (h2 : l2.nm = Sum.inl v) (h3 : l3.nm = Sum.inl u)
    (h4 : l4.nm = Sum.inl v)
    (hseg : ∀ l ∈ A ++ (B ++ (C ++ (Dm ++ E))), l.nm ≠ Sum.inl u ∧ l.nm ≠ Sum.inl v) :
    Word.Balanced (restW φ θ A B C Dm E) := by
  intro j
  have hb := hbal j
  subst hU
  by_cases hj : (j = u ∨ j = v)
  · have z : ∀ X : Word (Var ⊕ P) (MulAut S), (∀ l ∈ X, l.nm ≠ Sum.inl j) →
        ∀ b, Word.cnt X (Sum.inl j) b = 0 := fun X hX b => cnt_zero_of X _ hX b
    have hs : ∀ l ∈ A ++ (B ++ (C ++ (Dm ++ E))), l.nm ≠ Sum.inl j := by
      intro l hl
      rcases hj with rfl | rfl
      · exact (hseg l hl).1
      · exact (hseg l hl).2
    have zA := z A (fun l hl => hs l (by simp [hl]))
    have zB := z B (fun l hl => hs l (by simp [hl]))
    have zC := z C (fun l hl => hs l (by simp [hl]))
    have zD := z Dm (fun l hl => hs l (by simp [hl]))
    have zE := z E (fun l hl => hs l (by simp [hl]))
    simp [restW, cnt_append, cnt_twistW, zA, zB, zC, zD, zE]
  · push Not at hj
    have hne1 : (Sum.inl j : Var ⊕ P) ≠ Sum.inl u := fun h => hj.1 (Sum.inl.inj h)
    have hne2 : (Sum.inl j : Var ⊕ P) ≠ Sum.inl v := fun h => hj.2 (Sum.inl.inj h)
    simp only [cnt_append, cnt_cons, h1, h2, h3, h4, hne1.symm, hne2.symm, false_and,
      if_false] at hb
    simp only [restW, cnt_append, cnt_twistW]
    omega

theorem restW_occ {U A B C Dm E : Word (Var ⊕ P) (MulAut S)}
    {l1 l2 l3 l4 : Letter (Var ⊕ P) (MulAut S)} {u v : Var} (φ θ : MulAut S)
    (hU : U = A ++ l1 :: (B ++ l2 :: (C ++ l3 :: (Dm ++ l4 :: E))))
    (h1 : l1.nm = Sum.inl u) (h2 : l2.nm = Sum.inl v) (h3 : l3.nm = Sum.inl u)
    (h4 : l4.nm = Sum.inl v)
    (hseg : ∀ l ∈ A ++ (B ++ (C ++ (Dm ++ E))), l.nm ≠ Sum.inl u ∧ l.nm ≠ Sum.inl v) (j : Var) :
    Word.Occ (restW φ θ A B C Dm E) j ↔ Word.Occ U j ∧ j ≠ u ∧ j ≠ v := by
  have e1 : Word.Occ (restW φ θ A B C Dm E) j ↔ Word.Occ A j ∨ Word.Occ Dm j ∨ Word.Occ C j ∨
      Word.Occ B j ∨ Word.Occ E j := by
    simp only [restW, Occ_append, Occ_twistW]
  have e2 : Word.Occ U j ↔ Word.Occ A j ∨ (l1.nm = Sum.inl j ∨ (Word.Occ B j ∨ (l2.nm = Sum.inl j ∨
      (Word.Occ C j ∨ (l3.nm = Sum.inl j ∨ (Word.Occ Dm j ∨ (l4.nm = Sum.inl j ∨
      Word.Occ E j))))))) := by
    rw [hU]; simp only [Occ_append, Occ_cons]
  rw [e1, e2]
  have hA : Word.Occ A j → j ≠ u ∧ j ≠ v := by
    rintro ⟨l, hl, h⟩
    have := hseg l (by simp [hl])
    exact ⟨fun e => this.1 (by rw [h, e]), fun e => this.2 (by rw [h, e])⟩
  have hB : Word.Occ B j → j ≠ u ∧ j ≠ v := by
    rintro ⟨l, hl, h⟩
    have := hseg l (by simp [hl])
    exact ⟨fun e => this.1 (by rw [h, e]), fun e => this.2 (by rw [h, e])⟩
  have hC : Word.Occ C j → j ≠ u ∧ j ≠ v := by
    rintro ⟨l, hl, h⟩
    have := hseg l (by simp [hl])
    exact ⟨fun e => this.1 (by rw [h, e]), fun e => this.2 (by rw [h, e])⟩
  have hD : Word.Occ Dm j → j ≠ u ∧ j ≠ v := by
    rintro ⟨l, hl, h⟩
    have := hseg l (by simp [hl])
    exact ⟨fun e => this.1 (by rw [h, e]), fun e => this.2 (by rw [h, e])⟩
  have hE : Word.Occ E j → j ≠ u ∧ j ≠ v := by
    rintro ⟨l, hl, h⟩
    have := hseg l (by simp [hl])
    exact ⟨fun e => this.1 (by rw [h, e]), fun e => this.2 (by rw [h, e])⟩
  rw [h1, h2, h3, h4]
  simp only [Sum.inl.injEq]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases h with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · rcases h with h | h | h | h | h
      exacts [hA h, hD h, hC h, hB h, hE h]
  · rintro ⟨h, hu, hv⟩
    rcases h with h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact absurd h.symm hu
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact absurd h.symm hv
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd h.symm hu
    · exact Or.inr (Or.inl h)
    · exact absurd h.symm hv
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem restW_Kc (χ : Var → Option ℕ) {U A B C Dm E : Word (Var ⊕ P) (MulAut S)}
    {l1 l2 l3 l4 : Letter (Var ⊕ P) (MulAut S)} {u v : Var} (φ θ : MulAut S)
    (hU : U = A ++ l1 :: (B ++ l2 :: (C ++ l3 :: (Dm ++ l4 :: E))))
    (h1 : l1.nm = Sum.inl u) (h2 : l2.nm = Sum.inl v) (h3 : l3.nm = Sum.inl u)
    (h4 : l4.nm = Sum.inl v) (cu cv : ℕ) (hu : χ u = some cu) (hv : χ v = some cv) :
    Kc (colLetters χ (restW φ θ A B C Dm E)) ≤ Kc (colLetters χ U) := by
  have e1 : colLetters χ U = colLetters χ A ++ (cu, l1.neg) :: (colLetters χ B ++ (cv, l2.neg) ::
      (colLetters χ C ++ (cu, l3.neg) :: (colLetters χ Dm ++ (cv, l4.neg) :: colLetters χ E))) := by
    rw [hU]
    simp only [colLetters_append, colLetters_cons_col χ l1 u cu h1 hu,
      colLetters_cons_col χ l2 v cv h2 hv, colLetters_cons_col χ l3 u cu h3 hu,
      colLetters_cons_col χ l4 v cv h4 hv]
  have e2 : colLetters χ (restW φ θ A B C Dm E) = colLetters χ A ++ (colLetters χ Dm ++
      (colLetters χ C ++ (colLetters χ B ++ colLetters χ E))) := by
    simp only [restW, colLetters_append, colLetters_twistW]
  rw [e1, e2]
  refine le_trans (Kc_sublist ?_) (Kc_reorder (colLetters χ A) (colLetters χ B) (colLetters χ C)
    (colLetters χ Dm) (colLetters χ E) (cu, l1.neg) (cv, l2.neg) (cu, l3.neg) (cv, l4.neg) rfl rfl)
  refine List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ ?_)
  refine List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ ?_)
  refine List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ ?_)
  exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ (List.Sublist.refl _))

end NikolovSegal.RelComm
