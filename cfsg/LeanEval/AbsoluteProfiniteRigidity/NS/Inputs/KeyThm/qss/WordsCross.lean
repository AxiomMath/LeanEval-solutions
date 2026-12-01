module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.WordsDefs
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Algebra.BigOperators.Group.List.Basic

public section

namespace NikolovSegal.KeyThm.QSS

open scoped Classical

universe u v w w'

variable {Var : Type u} {P : Type v}

section Aux

variable {Θ : Type w}

lemma Word.cnt_cons (l : Letter (Var ⊕ P) Θ) (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P) (b : Bool) :
    Word.cnt (l :: w) n b = w.cnt n b + (if l.nm = n ∧ l.neg = b then 1 else 0) := by
  simp [Word.cnt, List.countP_cons]

lemma Word.cnt_append (w₁ w₂ : Word (Var ⊕ P) Θ) (n : Var ⊕ P) (b : Bool) :
    Word.cnt (w₁ ++ w₂) n b = w₁.cnt n b + w₂.cnt n b := by
  simp [Word.cnt, List.countP_append]

lemma Word.cnt_eq_zero {w : Word (Var ⊕ P) Θ} {n : Var ⊕ P} (h : ∀ l ∈ w, l.nm ≠ n) (b : Bool) :
    w.cnt n b = 0 := by
  simp only [Word.cnt, List.countP_eq_zero]
  intro l hl
  simp [h l hl]

lemma Word.cnt_pos {w : Word (Var ⊕ P) Θ} {n : Var ⊕ P} {l : Letter (Var ⊕ P) Θ} (hl : l ∈ w)
    (hn : l.nm = n) : 0 < w.cnt n l.neg := by
  simp only [Word.cnt, List.countP_pos_iff]
  exact ⟨l, hl, by simp [hn]⟩

lemma Word.Crossing.of_sublist {w w' : Word (Var ⊕ P) Θ} (h : w.Sublist w') (hc : w.Crossing) :
    w'.Crossing := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 h
  obtain ⟨i, j, k, l, u, v, hij, hjk, hkl, huv, hi, hj, hk, hl⟩ := hc
  have key : ∀ (i : ℕ) (n : Var ⊕ P), (w[i]?).map (·.nm) = some n →
      ∃ hi : i < w.length, (w'[(f ⟨i, hi⟩ : ℕ)]?).map (·.nm) = some n := by
    intro i n h
    have hi : i < w.length := by
      by_contra hc
      simp [List.getElem?_eq_none (not_lt.1 hc)] at h
    refine ⟨hi, ?_⟩
    have := hf ⟨i, hi⟩
    simp only [List.get_eq_getElem] at this
    rw [List.getElem?_eq_getElem (f ⟨i, hi⟩).isLt, ← this]
    simpa [List.getElem?_eq_getElem hi] using h
  obtain ⟨hi', hi2⟩ := key i _ hi
  obtain ⟨hj', hj2⟩ := key j _ hj
  obtain ⟨hk', hk2⟩ := key k _ hk
  obtain ⟨hl', hl2⟩ := key l _ hl
  refine ⟨_, _, _, _, u, v, ?_, ?_, ?_, huv, hi2, hj2, hk2, hl2⟩
  · exact f.lt_iff_lt.2 (Fin.mk_lt_mk.2 hij)
  · exact f.lt_iff_lt.2 (Fin.mk_lt_mk.2 hjk)
  · exact f.lt_iff_lt.2 (Fin.mk_lt_mk.2 hkl)

/-- The value of a letter once the twist is forgotten. -/
def fv {G : Type*} [Group G] (c : Var ⊕ P → G) (l : Letter (Var ⊕ P) Θ) : G :=
  if l.neg then (c l.nm)⁻¹ else c l.nm

/-- A balanced word with no crossing chords has trivial value (in any group). -/
lemma nc_value {G : Type*} [Group G] (c : Var ⊕ P → G) : ∀ (n : ℕ) (w : Word (Var ⊕ P) Θ),
    w.length = n → (∀ l ∈ w, ∃ j, l.nm = Sum.inl j) → w.Balanced → ¬ w.Crossing →
      (w.map (fv c)).prod = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hlen hall hbal hnc
  cases w with
  | nil => simp
  | cons x t =>
    obtain ⟨j, hj⟩ := hall x (by simp)
    have hb : ∀ b b' : Bool, Word.cnt (x :: t) (Sum.inl j) b = Word.cnt (x :: t) (Sum.inl j) b' ∧
        Word.cnt (x :: t) (Sum.inl j) b ≤ 1 := by
      have := hbal j
      intro b b'
      cases b <;> cases b' <;> omega
    have h1 := (hb (!x.neg) x.neg).1
    have h2 := (hb x.neg x.neg).2
    simp only [Word.cnt_cons, hj, true_and] at h1 h2
    have hne : x.neg ≠ !x.neg := by cases x.neg <;> simp
    simp [hne, hne.symm] at h1 h2
    have hc2 : 0 < Word.cnt t (Sum.inl j) (!x.neg) := by omega
    simp only [Word.cnt, List.countP_pos_iff] at hc2
    obtain ⟨y, hy, hy2⟩ := hc2
    simp only [decide_eq_true_eq] at hy2
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hy
    -- counts of `inl j` in `u`, `v`
    have hcu : ∀ s, Word.cnt u (Sum.inl j) s = 0 ∧ Word.cnt v (Sum.inl j) s = 0 := by
      intro s
      have e : ∀ s, Word.cnt (u ++ y :: v) (Sum.inl j) s =
          Word.cnt u (Sum.inl j) s + Word.cnt v (Sum.inl j) s + (if y.nm = Sum.inl j ∧ y.neg = s then 1 else 0) := by
        intro s
        rw [Word.cnt_append, Word.cnt_cons]; ring
      have e1 := e x.neg
      have e2 := e (!x.neg)
      rw [hy2.2] at e2
      simp [hy2.1, hne, hne.symm] at e1 e2
      cases s <;> cases hs : x.neg <;> simp_all <;> omega
    have hnoj : ∀ l ∈ u ++ v, l.nm ≠ Sum.inl j := by
      intro l hl hlj
      have key : ∀ (w : Word (Var ⊕ P) Θ), (∀ s, w.cnt (Sum.inl j) s = 0) → l ∈ w → False := by
        intro w hw hlw
        have := Word.cnt_pos hlw hlj
        rw [hw] at this
        exact lt_irrefl _ this
      rcases List.mem_append.1 hl with hl | hl
      · exact key u (fun s => (hcu s).1) hl
      · exact key v (fun s => (hcu s).2) hl
    -- no crossing: nothing is shared between `u` and `v`
    have hcross : ∀ q ∈ u, ∀ r ∈ v, q.nm ≠ r.nm := by
      intro q hq r hr heq
      apply hnc
      obtain ⟨m, hm⟩ := hall q (by simp [hq])
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
      obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 hr
      have hiu : i < u.length := (List.getElem?_eq_some_iff.1 hi).1
      have e1 : (x :: (u ++ y :: v))[i + 1]? = some q := by
        rw [List.getElem?_cons_succ, List.getElem?_append_left hiu, hi]
      have e2 : (x :: (u ++ y :: v))[u.length + 1]? = some y := by
        rw [List.getElem?_cons_succ, List.getElem?_append_right (le_refl _)]
        simp
      have e3 : (x :: (u ++ y :: v))[(u.length + i' + 1) + 1]? = some r := by
        rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
        have : u.length + i' + 1 - u.length = i' + 1 := by omega
        rw [this, List.getElem?_cons_succ, hi']
      have hmj : m ≠ j := by
        intro h
        exact hnoj q (by simp [hq]) (by rw [hm, h])
      refine ⟨0, i + 1, u.length + 1, u.length + i' + 1 + 1, j, m, by omega, by omega, by omega,
        hmj.symm, ?_, ?_, ?_, ?_⟩
      · simp [hj]
      · simp [e1, hm]
      · simp [e2, hy2.1]
      · simp [e3, ← heq, hm]
    have hcnt_split : ∀ m : Var, m ≠ j → ∀ s, Word.cnt (x :: (u ++ y :: v)) (Sum.inl m) s =
        Word.cnt u (Sum.inl m) s + Word.cnt v (Sum.inl m) s := by
      intro m hmj s
      rw [Word.cnt_cons, Word.cnt_append, Word.cnt_cons]
      have h3 : x.nm ≠ Sum.inl m := by rw [hj]; simpa using hmj.symm
      have h4 : y.nm ≠ Sum.inl m := by rw [hy2.1]; simpa using hmj.symm
      simp [h3, h4]
    have hbu : Word.Balanced u := by
      intro m
      by_cases hmj : m = j
      · subst hmj; simp [(hcu false).1, (hcu true).1]
      · by_cases hu : ∀ l ∈ u, l.nm ≠ Sum.inl m
        · simp [Word.cnt_eq_zero hu]
        · push Not at hu
          obtain ⟨q, hq, hqm⟩ := hu
          have hv : ∀ l ∈ v, l.nm ≠ Sum.inl m := fun r hr h => hcross q hq r hr (by rw [hqm, h])
          have := hbal m
          rw [hcnt_split m hmj, hcnt_split m hmj] at this
          simpa [Word.cnt_eq_zero hv] using this
    have hbv : Word.Balanced v := by
      intro m
      by_cases hmj : m = j
      · subst hmj; simp [(hcu false).2, (hcu true).2]
      · by_cases hv : ∀ l ∈ v, l.nm ≠ Sum.inl m
        · simp [Word.cnt_eq_zero hv]
        · push Not at hv
          obtain ⟨r, hr, hrm⟩ := hv
          have hu : ∀ l ∈ u, l.nm ≠ Sum.inl m := fun q hq h => hcross q hq r hr (by rw [hrm, h])
          have := hbal m
          rw [hcnt_split m hmj, hcnt_split m hmj] at this
          simpa [Word.cnt_eq_zero hu] using this
    have hsu : u.Sublist (x :: (u ++ y :: v)) :=
      (List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)
    have hsv : v.Sublist (x :: (u ++ y :: v)) :=
      ((List.sublist_cons_self y v).trans (List.sublist_append_right u _)).trans
        (List.sublist_cons_self _ _)
    simp only [List.length_cons, List.length_append] at hlen
    have hu1 := ih u.length (by omega) u rfl (fun l hl => hall l (by simp [hl])) hbu
      (fun h => hnc (h.of_sublist hsu))
    have hv1 := ih v.length (by omega) v rfl (fun l hl => hall l (by simp [hl])) hbv
      (fun h => hnc (h.of_sublist hsv))
    have hxy : fv c x * fv c y = 1 := by
      obtain ⟨hyn, hyneg⟩ := hy2
      simp only [fv, hyn, hyneg, hj]
      cases x.neg <;> simp
    simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append, hu1, hv1,
      mul_one, one_mul]
    exact hxy


lemma prod_split_central {α : Type*} {G : Type*} [Group G] (p : α → Bool) (f : α → G) :
    ∀ l : List α, (∀ a ∈ l, p a = false → ∀ g, Commute (f a) g) →
      (l.map f).prod = ((l.filter p).map f).prod * ((l.filter (fun a => !p a)).map f).prod := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    have ih := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, ih, mul_assoc]
    · have hp' : p a = false := by simpa using hp
      have hc := h a (by simp) hp' ((l.filter (fun a => !p a)).map f).prod
      have hc2 := h a (by simp) hp' (((l.filter p).map f).prod)
      simp [List.filter_cons, hp', ih]
      rw [← mul_assoc, ← mul_assoc, hc2.eq]

end Aux

lemma exists_inr {n : Var ⊕ P} (h : n.isLeft = false) : ∃ s, n = Sum.inr s := by
  cases n <;> simp_all

lemma exists_inl {n : Var ⊕ P} (h : n.isLeft = true) : ∃ j, n = Sum.inl j := by
  cases n <;> simp_all

/-- **W2.**  A balanced root word whose system has a solution `A` in a group `G₁` with trivial
`Θ`-action, all of whose equations have the same central value `z` of infinite order, has two
crossing chords. -/
theorem crossing_of_central {Θ : Type w} [Group Θ] (V : Finset P) (L : P → Word (Var ⊕ P) Θ)
    (k : P) (hk : k ∈ V) (R : Word (Var ⊕ P) Θ) (hR : Red.{u, v, w, w'} Θ V L k R) (hbal : R.Balanced)
    (hpar : R.ParOnce V k) (G₁ : Type w') [Group G₁] [MulDistribMulAction Θ G₁]
    (htriv : ∀ (θ : Θ) (g : G₁), θ • g = g) (A : Var → G₁) (z : G₁)
    (hz : ∀ g : G₁, Commute z g) (hord : ∀ n : ℕ, 0 < n → z ^ n ≠ 1)
    (hA : ∀ s ∈ V, Word.ev (Sum.elim A (fun _ => z)) (L s) = z) : R.Crossing := by
  by_contra hcr
  set a : Var ⊕ P → G₁ := Sum.elim A (fun _ => z) with ha
  have hev : ∀ l : Letter (Var ⊕ P) Θ, Letter.ev a l = fv a l := by
    intro l; simp [Letter.ev, fv, htriv]
  have hRz : Word.ev a R = z := by
    have h := (hR G₁ (fun _ => z) A).2 A (fun s hs _ => hA s hs)
    rw [← h]
    exact hA k hk
  have hRz' : (R.map (fv a)).prod = z := by
    have : Letter.ev a = fv a := funext hev
    rw [← this]; exact hRz
  -- the parameter letters
  have hcentral : ∀ l ∈ R, l.nm.isLeft = false → ∀ g, Commute (fv a l) g := by
    intro l _ hl g
    obtain ⟨s, hs⟩ := exists_inr hl
    simp only [fv, hs]
    have : a (Sum.inr s) = z := by simp [ha]
    rw [this]
    split_ifs
    · exact (hz g).inv_left
    · exact hz g
  have hsplit := prod_split_central (fun l : Letter (Var ⊕ P) Θ => l.nm.isLeft) (fv a) R hcentral
  have hparts : ((R.filter (fun l => !l.nm.isLeft)).map (fv a)).prod =
      (z⁻¹) ^ (R.filter (fun l => !l.nm.isLeft)).length := by
    rw [← List.length_map (f := fv a)]
    apply List.prod_eq_pow_card
    intro e he
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
    obtain ⟨hlR, hl2⟩ := List.mem_filter.1 hl
    have hl3 : l.nm.isLeft = false := by simpa using hl2
    obtain ⟨s, hs⟩ := exists_inr hl3
    have hneg : l.neg = true := by
      by_contra hn
      have hn' : l.neg = false := by simpa using hn
      have := Word.cnt_pos hlR hs
      rw [hn', (hpar s).1] at this
      exact lt_irrefl _ this
    simp [fv, hs, hneg, ha]
  -- the variable letters
  have hvar : ((R.filter (fun l => l.nm.isLeft)).map (fv a)).prod = 1 := by
    apply nc_value a _ _ rfl
    · intro l hl
      have := (List.mem_filter.1 hl).2
      obtain ⟨j, hj⟩ := exists_inl this
      exact ⟨j, hj⟩
    · intro j
      have hc : ∀ b, Word.cnt (R.filter (fun l => l.nm.isLeft)) (Sum.inl j) b =
          Word.cnt R (Sum.inl j) b := by
        intro b
        simp only [Word.cnt, List.countP_filter]
        apply List.countP_congr
        intro l _
        by_cases h : l.nm = Sum.inl j <;> simp [h]
      rw [hc, hc]
      exact hbal j
    · intro hc
      exact hcr (hc.of_sublist (List.filter_sublist))
  rw [hsplit, hvar, hparts, one_mul] at hRz'
  have h1 : (z ^ (R.filter (fun l => !l.nm.isLeft)).length)⁻¹ = z := by
    rw [← inv_pow]; exact hRz'
  have h2 : z ^ (R.filter (fun l => !l.nm.isLeft)).length = z⁻¹ := by
    exact inv_eq_iff_eq_inv.1 h1
  apply hord ((R.filter (fun l => !l.nm.isLeft)).length + 1) (Nat.succ_pos _)
  rw [pow_succ, h2, inv_mul_cancel]

end NikolovSegal.KeyThm.QSS
