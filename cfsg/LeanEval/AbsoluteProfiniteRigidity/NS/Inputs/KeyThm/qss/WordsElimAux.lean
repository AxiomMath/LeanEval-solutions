module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.WordsDefs

public section

namespace NikolovSegal.KeyThm.QSS

open scoped Classical

universe u v w w'

/-- Twist a letter by `θ`. -/
@[expose] def Letter.twist {N : Type u} {Θ : Type v} [Group Θ] (θ : Θ) (l : Letter N Θ) : Letter N Θ :=
  ⟨l.nm, l.neg, θ * l.tw⟩

@[simp] lemma Letter.twist_nm {N : Type u} {Θ : Type v} [Group Θ] (θ : Θ) (l : Letter N Θ) :
    (l.twist θ).nm = l.nm := rfl

@[simp] lemma Letter.twist_neg {N : Type u} {Θ : Type v} [Group Θ] (θ : Θ) (l : Letter N Θ) :
    (l.twist θ).neg = l.neg := rfl

section Ev

variable {N : Type u} {Θ : Type v} {G : Type w} [Group Θ] [Group G] [MulDistribMulAction Θ G]

lemma Letter.ev_twist (a : N → G) (θ : Θ) (l : Letter N Θ) :
    (l.twist θ).ev a = θ • l.ev a := by
  unfold Letter.ev Letter.twist
  by_cases h : l.neg <;> simp [h, mul_smul, smul_inv']

lemma Word.ev_map_twist (a : N → G) (θ : Θ) (w : Word N Θ) :
    Word.ev a (w.map (Letter.twist θ)) = θ • Word.ev a w := by
  induction w with
  | nil => simp [Word.ev]
  | cons l w ih =>
    simp only [Word.ev, List.map_cons, List.prod_cons] at ih ⊢
    rw [Letter.ev_twist, smul_mul', ih]

lemma Word.ev_append (a : N → G) (w₁ w₂ : Word N Θ) :
    Word.ev a (w₁ ++ w₂) = Word.ev a w₁ * Word.ev a w₂ := by
  simp [Word.ev]

lemma Word.ev_cons (a : N → G) (l : Letter N Θ) (w : Word N Θ) :
    Word.ev a (l :: w) = l.ev a * Word.ev a w := by
  simp [Word.ev]

lemma Word.ev_congr (a a' : N → G) (w : Word N Θ) (h : ∀ l ∈ w, a l.nm = a' l.nm) :
    Word.ev a w = Word.ev a' w := by
  unfold Word.ev
  congr 1
  apply List.map_congr_left
  intro l hl
  simp [Letter.ev, h l hl]

lemma Letter.ev_opp (a : N → G) (e e' : Letter N Θ) (h : e'.nm = e.nm) (hn : e'.neg = !e.neg)
    (θ : Θ) (htw : e'.tw = θ * e.tw) : e'.ev a = θ • (e.ev a)⁻¹ := by
  unfold Letter.ev
  cases hb : e.neg <;> simp [hb, hn, h, htw, mul_smul, smul_inv']

end Ev


section Count

variable {Var : Type u} {P : Type v} {Θ : Type w}

lemma cnt_add_eq (w : Word (Var ⊕ P) Θ) (j : Var) :
    w.cnt (Sum.inl j) false + w.cnt (Sum.inl j) true
      = w.countP (fun l => l.nm = Sum.inl j) := by
  induction w with
  | nil => simp [Word.cnt]
  | cons l w ih =>
    simp only [Word.cnt, List.countP_cons] at ih ⊢
    cases hb : l.neg <;> by_cases h : l.nm = Sum.inl j <;> simp [hb, h] at ih ⊢ <;> omega

lemma sum_split3 {α : Type*} (V : Finset α) (F : α → ℕ) {a b : α} (ha : a ∈ V) (hb : b ∈ V)
    (hab : b ≠ a) :
    ∑ s ∈ V, F s = F a + F b + ∑ s ∈ (V.erase a).erase b, F s := by
  rw [← Finset.add_sum_erase V F ha,
    ← Finset.add_sum_erase (V.erase a) F (Finset.mem_erase.2 ⟨hab, hb⟩)]
  ring

lemma decomp_word (w : Word (Var ⊕ P) Θ) (j : Var) (hocc : w.Occ j)
    (h1 : w.countP (fun l => l.nm = Sum.inl j) = 1) :
    ∃ U e W, w = U ++ e :: W ∧ e.nm = Sum.inl j ∧ (∀ l ∈ U, l.nm ≠ Sum.inl j) ∧
      (∀ l ∈ W, l.nm ≠ Sum.inl j) := by
  obtain ⟨e, he, hnm⟩ := hocc
  obtain ⟨U, W, rfl⟩ := List.append_of_mem he
  simp only [List.countP_append, List.countP_cons, hnm, decide_true, if_true] at h1
  have h0 : U.countP (fun l => l.nm = Sum.inl j) = 0 := by omega
  have h0' : W.countP (fun l => l.nm = Sum.inl j) = 0 := by omega
  refine ⟨U, e, W, rfl, hnm, ?_, ?_⟩
  · intro l hl h; simpa [h] using (List.countP_eq_zero.1 h0) l hl
  · intro l hl h; simpa [h] using (List.countP_eq_zero.1 h0') l hl

lemma cnt_decomp (U W : Word (Var ⊕ P) Θ) (e : Letter (Var ⊕ P) Θ) (j : Var)
    (he : e.nm = Sum.inl j) (hU : ∀ l ∈ U, l.nm ≠ Sum.inl j) (hW : ∀ l ∈ W, l.nm ≠ Sum.inl j)
    (b : Bool) : (U ++ e :: W).cnt (Sum.inl j) b = if e.neg = b then 1 else 0 := by
  have h1 : U.cnt (Sum.inl j) b = 0 := by
    simp only [Word.cnt]; rw [List.countP_eq_zero]
    intro l hl h; simp at h; exact hU l hl h.1
  have h2 : W.cnt (Sum.inl j) b = 0 := by
    simp only [Word.cnt]; rw [List.countP_eq_zero]
    intro l hl h; simp at h; exact hW l hl h.1
  simp only [Word.cnt, List.countP_append, List.countP_cons, he] at h1 h2 ⊢
  rw [h1, h2]
  by_cases h : e.neg = b <;> simp [h]

lemma exists_decomp (V : Finset P) (L : P → Word (Var ⊕ P) Θ) (hbal : BalancedFam V L)
    {ℓ s' : P} (hℓ : ℓ ∈ V) (hs' : s' ∈ V) (hne : s' ≠ ℓ) {j : Var}
    (h1 : (L ℓ).Occ j) (h2 : (L s').Occ j) :
    ∃ (U W P' Q : Word (Var ⊕ P) Θ) (e e' : Letter (Var ⊕ P) Θ), L ℓ = U ++ e :: W ∧
      L s' = P' ++ e' :: Q ∧ e.nm = Sum.inl j ∧ e'.nm = Sum.inl j ∧ e'.neg = !e.neg ∧
      (∀ l ∈ U ++ W ++ P' ++ Q, l.nm ≠ Sum.inl j) ∧
      ∀ s ∈ V, s ≠ ℓ → s ≠ s' → ¬ (L s).Occ j := by
  obtain ⟨hb1, hb2⟩ := hbal j
  set n : P → ℕ := fun s => (L s).countP (fun l => l.nm = Sum.inl j) with hn
  have hsum : ∑ s ∈ V, n s ≤ 2 := by
    have : ∑ s ∈ V, n s = ∑ s ∈ V, (L s).cnt (Sum.inl j) false
        + ∑ s ∈ V, (L s).cnt (Sum.inl j) true := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => (cnt_add_eq (L s) j).symm
    omega
  have hpos : ∀ s, (L s).Occ j → 1 ≤ n s := by
    intro s ⟨l, hl, hnm⟩
    have : 0 < n s := List.countP_pos_iff.2 ⟨l, hl, by simpa using hnm⟩
    omega
  have hsplit := sum_split3 V n hℓ hs' hne
  have hrest : ∑ s ∈ (V.erase ℓ).erase s', n s = 0 := by
    have := hpos ℓ h1; have := hpos s' h2; omega
  have nℓ : n ℓ = 1 := by have := hpos ℓ h1; have := hpos s' h2; omega
  have ns' : n s' = 1 := by have := hpos ℓ h1; have := hpos s' h2; omega
  obtain ⟨U, e, W, hLℓ, he, hU, hW⟩ := decomp_word (L ℓ) j h1 nℓ
  obtain ⟨P', e', Q, hLs, he', hP, hQ⟩ := decomp_word (L s') j h2 ns'
  have hothers : ∀ s ∈ V, s ≠ ℓ → s ≠ s' → ¬ (L s).Occ j := by
    intro s hs h1' h2' hocc
    have hmem : s ∈ (V.erase ℓ).erase s' := by
      simp [Finset.mem_erase, hs, h1', h2']
    have := (Finset.sum_eq_zero_iff.1 hrest) s hmem
    have := hpos s hocc
    omega
  refine ⟨U, W, P', Q, e, e', hLℓ, hLs, he, he', ?_, ?_, hothers⟩
  · by_contra hcon
    have hsame : e'.neg = e.neg := by
      cases h1 : e.neg <;> cases h2 : e'.neg <;> simp_all
    have c1 := cnt_decomp U W e j he hU hW e.neg
    have c2 := cnt_decomp P' Q e' j he' hP hQ e.neg
    rw [← hLℓ] at c1; rw [← hLs] at c2
    have hle : (L ℓ).cnt (Sum.inl j) e.neg + (L s').cnt (Sum.inl j) e.neg
        ≤ ∑ s ∈ V, (L s).cnt (Sum.inl j) e.neg := by
      rw [sum_split3 V (fun s => (L s).cnt (Sum.inl j) e.neg) hℓ hs' hne]
      omega
    have hb : ∑ s ∈ V, (L s).cnt (Sum.inl j) e.neg ≤ 1 := by
      cases h : e.neg <;> simp_all
    rw [c1, c2, hsame] at hle
    simp at hle
    omega
  · intro l hl
    simp only [List.mem_append] at hl
    rcases hl with ((hl | hl) | hl) | hl
    · exact hU l hl
    · exact hW l hl
    · exact hP l hl
    · exact hQ l hl

end Count


section Step

variable {Var : Type u} {P : Type v} {Θ : Type w}

lemma cnt_map_twist [Group Θ] (θ : Θ) (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P) (b : Bool) :
    Word.cnt (w.map (Letter.twist θ)) n b = w.cnt n b := by
  simp [Word.cnt, List.countP_map, Function.comp_def, Letter.twist]
  rfl

lemma cnt_of_free (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P) (b : Bool) (h : ∀ l ∈ w, l.nm ≠ n) :
    w.cnt n b = 0 := by
  simp only [Word.cnt]; rw [List.countP_eq_zero]
  intro l hl hh; simp at hh; exact h l hl hh.1

lemma cnt_cons_eq (l : Letter (Var ⊕ P) Θ) (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P) (b : Bool) :
    Word.cnt (l :: w) n b = (if l.nm = n ∧ l.neg = b then 1 else 0) + w.cnt n b := by
  simp only [Word.cnt, List.countP_cons]
  by_cases h : l.nm = n ∧ l.neg = b <;> simp [h] <;> omega

lemma cnt_append_eq (w₁ w₂ : Word (Var ⊕ P) Θ) (n : Var ⊕ P) (b : Bool) :
    Word.cnt (w₁ ++ w₂) n b = w₁.cnt n b + w₂.cnt n b := by
  simp [Word.cnt, List.countP_append]



/-- The elimination step. -/
lemma elim_step [Group Θ] (V : Finset P) (L : P → Word (Var ⊕ P) Θ) (k : P) (d : P → ℕ)
    (hpar : ∀ s ∈ V, ∀ l ∈ L s, ∀ t, l.nm = Sum.inr t → t ∉ V)
    (hbal : BalancedFam V L)
    (hd : ∀ s ∈ V, s ≠ k → ∃ s' ∈ V, d s' < d s ∧ ∃ j, (L s).Occ j ∧ (L s').Occ j)
    {ℓ s' : P} (hℓ : ℓ ∈ V) (hℓk : ℓ ≠ k) (hmax : ∀ s ∈ V, s ≠ k → d s ≤ d ℓ)
    (hs' : s' ∈ V) (hsℓ : s' ≠ ℓ) {j : Var} (h1 : (L ℓ).Occ j) (h2 : (L s').Occ j) :
    ∃ L' : P → Word (Var ⊕ P) Θ,
      (∀ s ∈ V.erase ℓ, ∀ l ∈ L' s, ∀ t, l.nm = Sum.inr t → t ∉ V.erase ℓ) ∧
      BalancedFam (V.erase ℓ) L' ∧
      (∀ s ∈ V.erase ℓ, s ≠ k → ∃ s'' ∈ V.erase ℓ, d s'' < d s ∧
        ∃ j, (L' s).Occ j ∧ (L' s'').Occ j) ∧
      (∀ R : Word (Var ⊕ P) Θ, (∀ i, R.Occ i → ∃ s ∈ V.erase ℓ, (L' s).Occ i) →
        Red.{u, v, w, w'} Θ (V.erase ℓ) L' k R → Red.{u, v, w, w'} Θ V L k R) ∧
      (∀ s ∈ V.erase ℓ, ∀ i, (L' s).Occ i → ∃ s0 ∈ V, (L s0).Occ i) ∧
      (∀ t b, t ≠ ℓ → ∑ s ∈ V.erase ℓ, Word.cnt (L' s) (Sum.inr t) b
          = ∑ s ∈ V, Word.cnt (L s) (Sum.inr t) b) ∧
      (∀ b, ∑ s ∈ V.erase ℓ, Word.cnt (L' s) (Sum.inr ℓ) b = if b then 1 else 0) := by
  obtain ⟨U, W, P', Q, e, e', hLℓ, hLs, he, he', hneg, hfree, hothers⟩ :=
    exists_decomp V L hbal hℓ hs' hsℓ h1 h2
  set θ : Θ := e'.tw * e.tw⁻¹ with hθ
  set new : Word (Var ⊕ P) Θ := P' ++ (W.map (Letter.twist θ) ++
    (⟨Sum.inr ℓ, true, θ⟩ :: (U.map (Letter.twist θ) ++ Q))) with hnew
  set L' : P → Word (Var ⊕ P) Θ := Function.update L s' new with hL'
  have F1 : ∀ s, s ≠ s' → L' s = L s := fun s hs => Function.update_of_ne hs _ _
  have F2 : L' s' = new := Function.update_self ..
  have hfU : ∀ l ∈ U, l.nm ≠ Sum.inl j := fun l hl => hfree l (by simp [hl])
  have hfW : ∀ l ∈ W, l.nm ≠ Sum.inl j := fun l hl => hfree l (by simp [hl])
  have hfP : ∀ l ∈ P', l.nm ≠ Sum.inl j := fun l hl => hfree l (by simp [hl])
  have hfQ : ∀ l ∈ Q, l.nm ≠ Sum.inl j := fun l hl => hfree l (by simp [hl])
  -- no `inl j` in `L' s` for `s ∈ V.erase ℓ`
  have F3 : ∀ s ∈ V.erase ℓ, ∀ l ∈ L' s, l.nm ≠ Sum.inl j := by
    intro s hs l hl
    have hsV := Finset.mem_of_mem_erase hs
    have hsl := Finset.ne_of_mem_erase hs
    by_cases hss : s = s'
    · subst hss
      rw [F2] at hl
      simp only [hnew, List.mem_append, List.mem_map, List.mem_cons] at hl
      rcases hl with hl | ⟨l0, hl0, rfl⟩ | rfl | ⟨l0, hl0, rfl⟩ | hl
      · exact hfP l hl
      · exact hfW l0 hl0
      · simp
      · exact hfU l0 hl0
      · exact hfQ l hl
    · rw [F1 s hss] at hl
      intro hh
      exact hothers s hsV hsl hss ⟨l, hl, hh⟩
  -- the algebraic key
  have F4 : ∀ {G : Type w'} [Group G] [MulDistribMulAction Θ G] (a : Var ⊕ P → G),
      Word.ev a (L ℓ) = a (Sum.inr ℓ) → Word.ev a new = Word.ev a (L s') := by
    intro G _ _ a hE
    rw [hLℓ, Word.ev_append, Word.ev_cons] at hE
    have hee : e'.ev a = θ • (e.ev a)⁻¹ :=
      Letter.ev_opp a e e' (by rw [he, he']) hneg θ (by simp [hθ])
    have hinv : (e.ev a)⁻¹ = Word.ev a W * (a (Sum.inr ℓ))⁻¹ * Word.ev a U := by
      rw [← hE]; group
    simp only [hnew, hLs, Word.ev_append, Word.ev_cons, Word.ev_map_twist]
    rw [hee, hinv]
    have : (⟨Sum.inr ℓ, true, θ⟩ : Letter (Var ⊕ P) Θ).ev a = (θ • a (Sum.inr ℓ))⁻¹ := by
      simp [Letter.ev]
    rw [this]
    simp only [smul_mul', smul_inv']
    group
  have F5 : ∀ {G : Type w'} [Group G] [MulDistribMulAction Θ G] (a : Var ⊕ P → G),
      Word.ev a (L ℓ) = a (Sum.inr ℓ) → ∀ s, Word.ev a (L' s) = Word.ev a (L s) := by
    intro G _ _ a hE s
    by_cases hs : s = s'
    · subst hs; rw [F2]; exact F4 a hE
    · rw [F1 s hs]

  have hs'' : s' ∈ V.erase ℓ := Finset.mem_erase.2 ⟨hsℓ, hs'⟩
  have Fcnt : ∀ n b, n ≠ Sum.inl j → n ≠ Sum.inr ℓ →
      ∑ s ∈ V.erase ℓ, Word.cnt (L' s) n b = ∑ s ∈ V, Word.cnt (L s) n b := by
    intro n b hn1 hn2
    rw [sum_split3 V (fun s => Word.cnt (L s) n b) hℓ hs' hsℓ]
    rw [← Finset.add_sum_erase (V.erase ℓ) _ hs'']
    have : ∑ s ∈ (V.erase ℓ).erase s', Word.cnt (L' s) n b
        = ∑ s ∈ (V.erase ℓ).erase s', Word.cnt (L s) n b :=
      Finset.sum_congr rfl fun s hs => by rw [F1 s (Finset.ne_of_mem_erase hs)]
    rw [this, F2]
    beta_reduce
    simp only [hnew, hLℓ, hLs, cnt_append_eq, cnt_cons_eq, cnt_map_twist, he, he']
    simp [hn1.symm, hn2.symm]
    omega
  have H2 : BalancedFam (V.erase ℓ) L' := by
    intro i
    by_cases hij : i = j
    · subst hij
      have z : ∀ b, ∑ s ∈ V.erase ℓ, Word.cnt (L' s) (Sum.inl i) b = 0 := fun b =>
        Finset.sum_eq_zero fun s hs => cnt_of_free _ _ _ (F3 s hs)
      simp [z]
    · have f1 := Fcnt (Sum.inl i) false (by simp [hij]) (by simp)
      have f2 := Fcnt (Sum.inl i) true (by simp [hij]) (by simp)
      rw [f1, f2]; exact hbal i
  have occL' : ∀ t ∈ V.erase ℓ, ∀ i0, i0 ≠ j → (L t).Occ i0 → (L' t).Occ i0 := by
    intro t ht i0 hi0 ⟨l, hl, hnm⟩
    by_cases hts : t = s'
    · rw [hts, F2]
      rw [hts, hLs] at hl
      simp only [List.mem_append, List.mem_cons] at hl
      refine ⟨l, ?_, hnm⟩
      simp only [hnew, List.mem_append, List.mem_cons, List.mem_map]
      rcases hl with hl | hl | hl
      · exact Or.inl hl
      · exfalso; rw [hl, he'] at hnm; exact hi0 (Sum.inl_injective hnm).symm
      · exact Or.inr (Or.inr (Or.inr (Or.inr hl)))
    · exact ⟨l, by rw [F1 t hts]; exact hl, hnm⟩
  have H3 : ∀ s ∈ V.erase ℓ, s ≠ k → ∃ s'' ∈ V.erase ℓ, d s'' < d s ∧
      ∃ i, (L' s).Occ i ∧ (L' s'').Occ i := by
    intro s hs hsk
    have hsV := Finset.mem_of_mem_erase hs
    obtain ⟨s2, hs2, hds, i0, hi1, hi2⟩ := hd s hsV hsk
    have hs2ℓ : s2 ≠ ℓ := by
      rintro rfl; have := hmax s hsV hsk; omega
    have hs2' : s2 ∈ V.erase ℓ := Finset.mem_erase.2 ⟨hs2ℓ, hs2⟩
    have hi0 : i0 ≠ j := by
      rintro rfl
      have hsl := Finset.ne_of_mem_erase hs
      have a1 : s = s' := by
        by_contra hh; exact hothers s hsV hsl hh hi1
      have a2 : s2 = s' := by
        by_contra hh; exact hothers s2 hs2 hs2ℓ hh hi2
      rw [a1, a2] at hds; exact absurd hds (lt_irrefl _)
    exact ⟨s2, hs2', hds, i0, occL' s hs i0 hi0 hi1, occL' s2 hs2' i0 hi0 hi2⟩
  have H5 : ∀ s ∈ V.erase ℓ, ∀ i, (L' s).Occ i → ∃ s0 ∈ V, (L s0).Occ i := by
    intro s hs i ⟨l, hl, hnm⟩
    have hsV := Finset.mem_of_mem_erase hs
    by_cases hss : s = s'
    · rw [hss, F2] at hl
      simp only [hnew, List.mem_append, List.mem_map, List.mem_cons] at hl
      rcases hl with hl | ⟨l0, hl0, rfl⟩ | rfl | ⟨l0, hl0, rfl⟩ | hl
      · exact ⟨s', hs', l, by rw [hLs]; simp [hl], hnm⟩
      · exact ⟨ℓ, hℓ, l0, by rw [hLℓ]; simp [hl0], hnm⟩
      · simp at hnm
      · exact ⟨ℓ, hℓ, l0, by rw [hLℓ]; simp [hl0], hnm⟩
      · exact ⟨s', hs', l, by rw [hLs]; simp [hl], hnm⟩
    · rw [F1 s hss] at hl; exact ⟨s, hsV, l, hl, hnm⟩
  have hfreeV : ∀ s ∈ V, ∀ l ∈ L s, l.nm ≠ Sum.inr ℓ := fun s hs l hl hh => hpar s hs l hl ℓ hh hℓ
  have fP : ∀ l ∈ P', l.nm ≠ Sum.inr ℓ := fun l hl => hfreeV s' hs' l (by rw [hLs]; simp [hl])
  have fQ : ∀ l ∈ Q, l.nm ≠ Sum.inr ℓ := fun l hl => hfreeV s' hs' l (by rw [hLs]; simp [hl])
  have fU : ∀ l ∈ U, l.nm ≠ Sum.inr ℓ := fun l hl => hfreeV ℓ hℓ l (by rw [hLℓ]; simp [hl])
  have fW : ∀ l ∈ W, l.nm ≠ Sum.inr ℓ := fun l hl => hfreeV ℓ hℓ l (by rw [hLℓ]; simp [hl])
  have H7 : ∀ b, ∑ s ∈ V.erase ℓ, Word.cnt (L' s) (Sum.inr ℓ) b = if b then 1 else 0 := by
    intro b
    rw [← Finset.add_sum_erase (V.erase ℓ) _ hs'']
    have hz : ∑ s ∈ (V.erase ℓ).erase s', Word.cnt (L' s) (Sum.inr ℓ) b = 0 :=
      Finset.sum_eq_zero fun s hs => by
        rw [F1 s (Finset.ne_of_mem_erase hs)]
        exact cnt_of_free _ _ _ (hfreeV s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)))
    rw [hz, F2]
    simp only [hnew, cnt_append_eq, cnt_cons_eq, cnt_map_twist, cnt_of_free P' (Sum.inr ℓ) b fP,
      cnt_of_free Q (Sum.inr ℓ) b fQ, cnt_of_free U (Sum.inr ℓ) b fU,
      cnt_of_free W (Sum.inr ℓ) b fW]
    cases b <;> simp
  have H1 : ∀ s ∈ V.erase ℓ, ∀ l ∈ L' s, ∀ t, l.nm = Sum.inr t → t ∉ V.erase ℓ := by
    intro s hs l hl t ht htm
    have hsV := Finset.mem_of_mem_erase hs
    have key : ∀ s0 ∈ V, ∀ l ∈ L s0, ∀ t, l.nm = Sum.inr t → t ∉ V.erase ℓ :=
      fun s0 h0 l hl t ht h => hpar s0 h0 l hl t ht (Finset.mem_of_mem_erase h)
    by_cases hss : s = s'
    · rw [hss, F2] at hl
      simp only [hnew, List.mem_append, List.mem_map, List.mem_cons] at hl
      rcases hl with hl | ⟨l0, hl0, rfl⟩ | rfl | ⟨l0, hl0, rfl⟩ | hl
      · exact key s' hs' l (by rw [hLs]; simp [hl]) t ht htm
      · exact key ℓ hℓ l0 (by rw [hLℓ]; simp [hl0]) t ht htm
      · have : ℓ = t := Sum.inr_injective ht
        rw [← this] at htm; simp at htm
      · exact key ℓ hℓ l0 (by rw [hLℓ]; simp [hl0]) t ht htm
      · exact key s' hs' l (by rw [hLs]; simp [hl]) t ht htm
    · rw [F1 s hss] at hl; exact key s hsV l hl t ht htm
  have Fred : ∀ R : Word (Var ⊕ P) Θ, (∀ i, R.Occ i → ∃ s ∈ V.erase ℓ, (L' s).Occ i) →
      Red.{u, v, w, w'} Θ (V.erase ℓ) L' k R → Red.{u, v, w, w'} Θ V L k R := by
    intro R hocc hred G _ _ κ f
    obtain ⟨⟨v0, hv0f, hv0sol⟩, hv0u⟩ := hred G κ f
    obtain ⟨c, hc⟩ : ∃ c : G, c = (Word.ev (Sum.elim v0 κ) U)⁻¹ * κ ℓ
      * (Word.ev (Sum.elim v0 κ) W)⁻¹ := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x : G, x = e.tw⁻¹ • (if e.neg then c⁻¹ else c) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : Var → G, v = Function.update v0 j x := ⟨_, rfl⟩
    have hagree : ∀ l : Letter (Var ⊕ P) Θ, l.nm ≠ Sum.inl j →
        Sum.elim v κ l.nm = Sum.elim v0 κ l.nm := by
      intro l hl
      rcases h : l.nm with i | t
      · have hij : i ≠ j := fun h' => hl (by rw [h, h'])
        simp [hv, Function.update_of_ne hij]
      · simp
    have hevfree : ∀ w : Word (Var ⊕ P) Θ, (∀ l ∈ w, l.nm ≠ Sum.inl j) →
        Word.ev (Sum.elim v κ) w = Word.ev (Sum.elim v0 κ) w :=
      fun w hw => Word.ev_congr _ _ w fun l hl => hagree l (hw l hl)
    have hae : e.ev (Sum.elim v κ) = c := by
      have : Sum.elim v κ e.nm = x := by simp [he, hv]
      unfold Letter.ev; rw [this]
      by_cases hneg' : e.neg <;> simp [hneg', hx]
    have hEℓ : Word.ev (Sum.elim v κ) (L ℓ) = Sum.elim v κ (Sum.inr ℓ) := by
      rw [hLℓ, Word.ev_append, Word.ev_cons, hae, hevfree U hfU, hevfree W hfW]
      have : Sum.elim v κ (Sum.inr ℓ) = κ ℓ := by simp
      rw [this, hc]; group
    refine ⟨⟨v, ?_, ?_⟩, ?_⟩
    · intro i hi
      obtain ⟨s, hs, hocc'⟩ := hocc i hi
      have hij : i ≠ j := by
        rintro rfl
        obtain ⟨l, hl, hnm⟩ := hocc'
        exact F3 s hs l hl hnm
      rw [hv, Function.update_of_ne hij]; exact hv0f i hi
    · intro s hs hsk
      by_cases hsl : s = ℓ
      · rw [hsl, hEℓ]; simp
      · have hsV' : s ∈ V.erase ℓ := Finset.mem_erase.2 ⟨hsl, hs⟩
        have := hv0sol s hsV' hsk
        rw [← F5 _ hEℓ s, hevfree _ (F3 s hsV')]; exact this
    · intro v1 hv1
      have hE1 : Word.ev (Sum.elim v1 κ) (L ℓ) = (Sum.elim v1 κ) (Sum.inr ℓ) := by
        rw [hv1 ℓ hℓ hℓk]; rfl
      have h := hv0u v1 (fun s hs hsk => by
        rw [F5 _ hE1 s]; exact hv1 s (Finset.mem_of_mem_erase hs) hsk)
      rw [F5 _ hE1 k] at h; exact h
  exact ⟨L', H1, H2, H3, Fred, H5,
    fun t b ht => Fcnt (Sum.inr t) b (by simp) (by simpa using ht), H7⟩

end Step

end NikolovSegal.KeyThm.QSS
