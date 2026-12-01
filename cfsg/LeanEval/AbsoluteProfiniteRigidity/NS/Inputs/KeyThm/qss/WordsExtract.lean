module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.WordsDefs
import all LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.WordsDefs

public section

namespace NikolovSegal.KeyThm.QSS

open scoped Classical

universe u v w w'

variable {Var : Type u} {P : Type v}

theorem extract_key {S : Type*} [Group S] (A B C D E : S) (α1 α3 β2 β4 : MulAut S) :
    ∃ (a' b' : MulAut S) (W : S), ∀ ξ η : S, ∃ x y : S,
      A * α1 x * B * β2 y * C * (α3 x)⁻¹ * D * (β4 y)⁻¹ * E = twistComm a' b' ξ η * W := by
  let φ : MulAut S := α3 * α1⁻¹
  let θi : MulAut S := β4 * β2⁻¹
  let c := B * C
  refine ⟨MulAut.conj A * (MulAut.conj c * φ) * (MulAut.conj A)⁻¹,
    MulAut.conj A * (MulAut.conj (c * D) * θi * (MulAut.conj B)⁻¹) * (MulAut.conj A)⁻¹,
    A * (c * D) * E, fun ξ η => ?_⟩
  set ξ0 := A⁻¹ * ξ * A with hξ0
  set η0 := A⁻¹ * η * A with hη0
  refine ⟨α1⁻¹ ξ0⁻¹, (β4⁻¹) ((θi (B⁻¹ * η0 * B))⁻¹), ?_⟩
  have h3 : α3 (α1⁻¹ ξ0⁻¹) = (φ ξ0)⁻¹ := by
    simp [φ, map_inv]
  have h2 : β2 ((β4⁻¹) ((θi (B⁻¹ * η0 * B))⁻¹)) = (B⁻¹ * η0 * B)⁻¹ := by
    simp [θi, map_inv]
  have h4 : β4 ((β4⁻¹) ((θi (B⁻¹ * η0 * B))⁻¹)) = (θi (B⁻¹ * η0 * B))⁻¹ := by
    simp
  rw [h3, h2, h4]
  simp only [twistComm, MulAut.mul_apply, MulAut.inv_apply, MulAut.conj_apply, MulAut.conj_symm_apply, MulAut.apply_inv_self, MulAut.inv_apply_self]
  rw [MulEquiv.apply_symm_apply, ← hξ0, ← hη0]
  have e1 : ξ = A * ξ0 * A⁻¹ := by rw [hξ0]; group
  have e2 : η = A * η0 * A⁻¹ := by rw [hη0]; group
  rw [e1, e2]
  generalize φ ξ0 = p
  generalize θi (B⁻¹ * η0 * B) = q
  simp only [c, inv_inv]
  group


/-- Signed value of an automorphism image: `(α x)^{±1}`. -/
noncomputable def sg {S : Type*} [Group S] (s : Bool) (α : MulAut S) (x : S) : S :=
  if s then (α x)⁻¹ else α x

theorem extract_key_signed {S : Type*} [Group S] (A B C D E : S) (n1 n2 : Bool)
    (α1 α3 β2 β4 : MulAut S) :
    ∃ (a' b' : MulAut S) (W : S), ∀ ξ η : S, ∃ x y : S,
      A * sg n1 α1 x * B * sg n2 β2 y * C * sg (!n1) α3 x * D * sg (!n2) β4 y * E =
        twistComm a' b' ξ η * W := by
  obtain ⟨a', b', W, h⟩ := extract_key A B C D E α1 α3 β2 β4
  refine ⟨a', b', W, fun ξ η => ?_⟩
  obtain ⟨x, y, hxy⟩ := h ξ η
  cases n1 <;> cases n2
  · exact ⟨x, y, by simpa [sg] using hxy⟩
  · exact ⟨x, y⁻¹, by simpa [sg] using hxy⟩
  · exact ⟨x⁻¹, y, by simpa [sg] using hxy⟩
  · exact ⟨x⁻¹, y⁻¹, by simpa [sg] using hxy⟩

theorem list_split_at {α : Type*} (w : List α) (n : ℕ) (x : α) (h : w[n]? = some x) :
    ∃ A r, w = A ++ x :: r ∧ A.length = n := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hn, rfl⟩ := h
  refine ⟨w.take n, w.drop (n + 1), ?_, by simp [hn.le]⟩
  rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]

theorem list_idx_tail {α : Type*} (A : List α) (x : α) (r : List α) (j : ℕ) (hj : A.length < j) :
    (A ++ x :: r)[j]? = r[j - A.length - 1]? := by
  rw [List.getElem?_append_right (by omega)]
  obtain ⟨m, hm⟩ : ∃ m, j - A.length = m + 1 := ⟨j - A.length - 1, by omega⟩
  rw [hm]; simp

theorem Word.ev_append_ex {N : Type*} {Θ : Type*} {G : Type*} [Group Θ] [Group G]
    [MulDistribMulAction Θ G] (a : N → G) (w1 w2 : Word N Θ) :
    Word.ev a (w1 ++ w2) = Word.ev a w1 * Word.ev a w2 := by
  simp [Word.ev]

theorem Word.ev_cons_ex {N : Type*} {Θ : Type*} {G : Type*} [Group Θ] [Group G]
    [MulDistribMulAction Θ G] (a : N → G) (l : Letter N Θ) (w : Word N Θ) :
    Word.ev a (l :: w) = Letter.ev a l * Word.ev a w := by
  simp [Word.ev]

theorem Word.ev_congr_ex {N : Type*} {Θ : Type*} {G : Type*} [Group Θ] [Group G]
    [MulDistribMulAction Θ G] (a b : N → G) (w : Word N Θ) (h : ∀ l ∈ w, a l.nm = b l.nm) :
    Word.ev a w = Word.ev b w := by
  unfold Word.ev
  congr 1
  apply List.map_congr_left
  intro l hl
  simp [Letter.ev, h l hl]

theorem nm_ne_of_cnt {Θ : Type*} (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P)
    (h0 : w.cnt n false = 0) (h1 : w.cnt n true = 0) : ∀ l ∈ w, l.nm ≠ n := by
  intro l hl hn
  simp only [Word.cnt, List.countP_eq_zero] at h0 h1
  cases hb : l.neg
  · exact h0 l hl (by simp [hn, hb])
  · exact h1 l hl (by simp [hn, hb])

theorem cnt_append {Θ : Type*} (w1 w2 : Word (Var ⊕ P) Θ) (n : Var ⊕ P) (b : Bool) :
    Word.cnt (w1 ++ w2) n b = w1.cnt n b + w2.cnt n b := by
  simp [Word.cnt, List.countP_append]

theorem cnt_cons {Θ : Type*} (l : Letter (Var ⊕ P) Θ) (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P)
    (b : Bool) : Word.cnt (l :: w) n b = (if l.nm = n ∧ l.neg = b then 1 else 0) + w.cnt n b := by
  simp only [Word.cnt, List.countP_cons]
  split_ifs <;> simp_all <;> omega

/-- **W3.**  Extraction of a twisted commutator from two crossing chords. -/
theorem extract_twisted {S : Type w'} [Group S] (R : Word (Var ⊕ P) (MulAut S))
    (hbal : R.Balanced) (hcr : R.Crossing) :
    ∃ u v : Var, u ≠ v ∧ R.Occ u ∧ R.Occ v ∧
      ∀ (κ : P → S) (f : Var → S), ∃ (a' b' : MulAut S) (W : S), ∀ ξ η : S,
        ∃ f' : Var → S, (∀ j, j ≠ u → j ≠ v → f' j = f j) ∧
          Word.ev (Sum.elim f' κ) R = twistComm a' b' ξ η * W := by
  obtain ⟨i, j, k, l, u, v, hij, hjk, hkl, huv, h1, h2, h3, h4⟩ := hcr
  simp only [Option.map_eq_some_iff] at h1 h2 h3 h4
  obtain ⟨l1, e1, n1⟩ := h1
  obtain ⟨l2, e2, n2⟩ := h2
  obtain ⟨l3, e3, n3⟩ := h3
  obtain ⟨l4, e4, n4⟩ := h4
  obtain ⟨A, R1, rfl, hA⟩ := list_split_at R i l1 e1
  rw [list_idx_tail A l1 R1 j (by omega)] at e2
  rw [list_idx_tail A l1 R1 k (by omega)] at e3
  rw [list_idx_tail A l1 R1 l (by omega)] at e4
  obtain ⟨B, R2, rfl, hB⟩ := list_split_at R1 _ l2 e2
  rw [list_idx_tail B l2 R2 _ (by omega)] at e3 e4
  obtain ⟨C, R3, rfl, hC⟩ := list_split_at R2 _ l3 e3
  rw [list_idx_tail C l3 R3 _ (by omega)] at e4
  obtain ⟨D, E, rfl, hD⟩ := list_split_at R3 _ l4 e4
  have zu : l3.neg = !l1.neg ∧
      (Word.cnt A (Sum.inl u) false = 0 ∧ Word.cnt A (Sum.inl u) true = 0) ∧
      (Word.cnt B (Sum.inl u) false = 0 ∧ Word.cnt B (Sum.inl u) true = 0) ∧
      (Word.cnt C (Sum.inl u) false = 0 ∧ Word.cnt C (Sum.inl u) true = 0) ∧
      (Word.cnt D (Sum.inl u) false = 0 ∧ Word.cnt D (Sum.inl u) true = 0) ∧
      (Word.cnt E (Sum.inl u) false = 0 ∧ Word.cnt E (Sum.inl u) true = 0) := by
    obtain ⟨b1, b2⟩ := hbal u
    simp only [cnt_append, cnt_cons, n1, n2, n3, n4, huv, huv.symm, false_and, and_false,
      if_false, true_and, Sum.inl.injEq] at b1 b2
    cases h1 : l1.neg <;> cases h3 : l3.neg <;> simp [h1, h3] at b1 b2 ⊢ <;> omega
  have zv : l4.neg = !l2.neg ∧
      (Word.cnt A (Sum.inl v) false = 0 ∧ Word.cnt A (Sum.inl v) true = 0) ∧
      (Word.cnt B (Sum.inl v) false = 0 ∧ Word.cnt B (Sum.inl v) true = 0) ∧
      (Word.cnt C (Sum.inl v) false = 0 ∧ Word.cnt C (Sum.inl v) true = 0) ∧
      (Word.cnt D (Sum.inl v) false = 0 ∧ Word.cnt D (Sum.inl v) true = 0) ∧
      (Word.cnt E (Sum.inl v) false = 0 ∧ Word.cnt E (Sum.inl v) true = 0) := by
    obtain ⟨b1, b2⟩ := hbal v
    simp only [cnt_append, cnt_cons, n1, n2, n3, n4, huv, huv.symm, false_and, and_false,
      if_false, true_and, Sum.inl.injEq] at b1 b2
    cases h1 : l2.neg <;> cases h3 : l4.neg <;> simp [h1, h3] at b1 b2 ⊢ <;> omega
  obtain ⟨s3, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1', e2'⟩⟩ := zu
  obtain ⟨s4, ⟨a3, a4⟩, ⟨b3, b4⟩, ⟨c3, c4⟩, ⟨d3, d4⟩, ⟨e3', e4'⟩⟩ := zv
  have segA := fun l hl => (⟨nm_ne_of_cnt A _ a1 a2 l hl, nm_ne_of_cnt A _ a3 a4 l hl⟩ :
    l.nm ≠ Sum.inl u ∧ l.nm ≠ Sum.inl v)
  have segB := fun l hl => (⟨nm_ne_of_cnt B _ b1 b2 l hl, nm_ne_of_cnt B _ b3 b4 l hl⟩ :
    l.nm ≠ Sum.inl u ∧ l.nm ≠ Sum.inl v)
  have segC := fun l hl => (⟨nm_ne_of_cnt C _ c1 c2 l hl, nm_ne_of_cnt C _ c3 c4 l hl⟩ :
    l.nm ≠ Sum.inl u ∧ l.nm ≠ Sum.inl v)
  have segD := fun l hl => (⟨nm_ne_of_cnt D _ d1 d2 l hl, nm_ne_of_cnt D _ d3 d4 l hl⟩ :
    l.nm ≠ Sum.inl u ∧ l.nm ≠ Sum.inl v)
  have segE := fun l hl => (⟨nm_ne_of_cnt E _ e1' e2' l hl, nm_ne_of_cnt E _ e3' e4' l hl⟩ :
    l.nm ≠ Sum.inl u ∧ l.nm ≠ Sum.inl v)
  refine ⟨u, v, huv, ⟨l1, by simp, n1⟩, ⟨l2, by simp, n2⟩, ?_⟩
  intro κ f
  obtain ⟨a', b', W, h⟩ := extract_key_signed (Word.ev (Sum.elim f κ) A) (Word.ev (Sum.elim f κ) B)
    (Word.ev (Sum.elim f κ) C) (Word.ev (Sum.elim f κ) D) (Word.ev (Sum.elim f κ) E)
    l1.neg l2.neg l1.tw l3.tw l2.tw l4.tw
  refine ⟨a', b', W, fun ξ η => ?_⟩
  obtain ⟨x, y, hxy⟩ := h ξ η
  refine ⟨Function.update (Function.update f u x) v y, ?_, ?_⟩
  · intro j hju hjv
    simp [Function.update_of_ne hju, Function.update_of_ne hjv]
  · have cong : ∀ Z : Word (Var ⊕ P) (MulAut S), (∀ l ∈ Z, l.nm ≠ Sum.inl u ∧ l.nm ≠ Sum.inl v) →
        Word.ev (Sum.elim (Function.update (Function.update f u x) v y) κ) Z =
          Word.ev (Sum.elim f κ) Z := by
      intro Z hZ
      apply Word.ev_congr_ex
      intro l hl
      obtain ⟨hl1, hl2⟩ := hZ l hl
      rcases hn : l.nm with j | s
      · rw [hn] at hl1 hl2
        have hju : j ≠ u := fun h => hl1 (by rw [h])
        have hjv : j ≠ v := fun h => hl2 (by rw [h])
        simp [Function.update_of_ne hju, Function.update_of_ne hjv]
      · simp
    have hu' : (Sum.elim (Function.update (Function.update f u x) v y) κ) (Sum.inl u) = x := by
      simp [Function.update_of_ne huv]
    have hv' : (Sum.elim (Function.update (Function.update f u x) v y) κ) (Sum.inl v) = y := by
      simp
    have L1 : Letter.ev (Sum.elim (Function.update (Function.update f u x) v y) κ) l1 =
        sg l1.neg l1.tw x := by simp only [Letter.ev, sg, n1, hu', MulAut.smul_def]
    have L3 : Letter.ev (Sum.elim (Function.update (Function.update f u x) v y) κ) l3 =
        sg (!l1.neg) l3.tw x := by simp only [Letter.ev, sg, n3, hu', MulAut.smul_def, s3]
    have L2 : Letter.ev (Sum.elim (Function.update (Function.update f u x) v y) κ) l2 =
        sg l2.neg l2.tw y := by simp only [Letter.ev, sg, n2, hv', MulAut.smul_def]
    have L4 : Letter.ev (Sum.elim (Function.update (Function.update f u x) v y) κ) l4 =
        sg (!l2.neg) l4.tw y := by simp only [Letter.ev, sg, n4, hv', MulAut.smul_def, s4]
    rw [← hxy]
    simp only [Word.ev_append_ex, Word.ev_cons_ex, cong A segA, cong B segB, cong C segC, cong D segD,
      cong E segE, L1, L2, L3, L4, mul_assoc]

end NikolovSegal.KeyThm.QSS
