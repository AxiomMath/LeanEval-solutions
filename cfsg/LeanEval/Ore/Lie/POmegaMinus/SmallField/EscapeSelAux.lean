module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeAlg

/-! # Escape, selection: `𝔽₂` linear-algebra helpers for `select_move`. -/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem sel_char (hK2 : Nat.card K = 2) : (∀ c : K, c = 0 ∨ c = 1) ∧ (2 : K) = 0 := by
  classical
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype K := Fintype.ofFinite K
  have h : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card]; exact hK2
  obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset K).card = 2 by rw [Finset.card_univ]; exact h)
  have hm : ∀ c : K, c = x ∨ c = y := fun c => by
    have : c ∈ (Finset.univ : Finset K) := Finset.mem_univ c
    rw [hu] at this; simpa using this
  have hc : ∀ c : K, c = 0 ∨ c = 1 := fun c => by
    have h0 := hm 0; have h1 := hm 1; have hc := hm c
    have h01 : (0 : K) ≠ 1 := zero_ne_one
    grind
  refine ⟨hc, ?_⟩
  rcases hc (1 + 1) with h | h
  · simpa [one_add_one_eq_two] using h
  · exact absurd (by simpa using h : (1 : K) = 0) one_ne_zero

theorem sel_W (hc : ∀ c : K, c = 0 ∨ c = 1) (h2 : (2 : K) = 0) (hm : 3 ≤ m)
    (φ : (Fin m → K) → (Fin m → K)) (hφ : ∀ x y, φ (x + y) = φ x + φ y)
    (a b : Fin m → K) (hb : b ≠ 0) (hab : a ⬝ᵥ b = 0) :
    φ a = 0 ∨ φ a = b ∨ ∃ x, x ⬝ᵥ b = 0 ∧ x ≠ a ∧ φ x ≠ 0 ∧ φ x ≠ b := by
  by_contra H
  push_neg at H
  obtain ⟨H1, H2, H3⟩ := H
  have hdd : ∀ c : K, c + c = 0 := fun c => by linear_combination c * h2
  have hY : ∀ y, y ⬝ᵥ b = 0 → y ≠ 0 → y ≠ a → False := by
    intro y hy hy0 hya
    have hy' : y + a ≠ a := fun h => hy0 (by simpa using h)
    have e1 : φ y = 0 ∨ φ y = b := by
      by_cases h : φ y = 0
      · exact Or.inl h
      · exact Or.inr (H3 y hy hya h)
    have e2 : φ (y + a) = 0 ∨ φ (y + a) = b := by
      by_cases h : φ (y + a) = 0
      · exact Or.inl h
      · exact Or.inr (H3 (y + a) (by rw [add_dotProduct, hy, hab, add_zero]) hy' h)
    rw [hφ] at e2
    have hbb : b + b = 0 := by
      ext i; simp only [Pi.add_apply, Pi.zero_apply]; exact hdd _
    have hnb : -b = b := neg_eq_of_add_eq_zero_right hbb
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1] at e2
    · exact H1 (by simpa using e2)
    · exact H2 (by simpa using e2)
    · exact H2 (by rw [eq_neg_of_add_eq_zero_right e2, hnb])
    · exact H1 (by simpa using e2)
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra h; push_neg at h; exact hb (funext h)
  have hbi : b i = 1 := (hc _).resolve_left hi
  obtain ⟨j, k, hj, hk, hjk⟩ : ∃ j k : Fin m, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
    have ne : ∀ u v : Fin m, u.val ≠ v.val → u ≠ v := fun u v h h' => h (by rw [h'])
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ne _ _ (by simp; omega), ne _ _ (by simp; omega),
        ne _ _ (by simp)⟩
    · by_cases h1 : i.val = 1
      · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ne _ _ (by simp; omega), ne _ _ (by simp; omega),
          ne _ _ (by simp)⟩
      · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ne _ _ (by simp; omega), ne _ _ (by simp; omega),
          ne _ _ (by simp)⟩
  have hw : ∀ l, l ≠ i → (Pi.single l (1 : K) + Pi.single i (b l)) ⬝ᵥ b = 0 := by
    intro l hl
    rw [add_dotProduct, single_dotProduct, single_dotProduct, hbi]
    linear_combination b l * h2
  have hw0 : ∀ l, l ≠ i → (Pi.single l (1 : K) + Pi.single i (b l) : Fin m → K) l = 1 := by
    intro l hl; simp [Pi.single_apply, hl.symm]
  have hw1 : ∀ l, l ≠ i → ∀ l', l' ≠ l → l' ≠ i → (Pi.single l (1 : K) + Pi.single i (b l) : Fin m → K) l' = 0 := by
    intro l hl l' h1 h2; simp [Pi.single_apply, h1, h2]
  have hne0 : ∀ l, l ≠ i → (Pi.single l (1 : K) + Pi.single i (b l) : Fin m → K) ≠ 0 := by
    intro l hl h
    have := hw0 l hl; rw [h] at this; simp at this
  by_cases hja : (Pi.single j (1 : K) + Pi.single i (b j) : Fin m → K) = a
  · refine hY (Pi.single k (1 : K) + Pi.single i (b k)) (hw k hk) (hne0 k hk) ?_
    intro h
    have h1 := hw1 k hk j hjk hj
    have h2' := hw0 j hj
    rw [h] at h1; rw [hja] at h2'
    exact one_ne_zero (h2'.symm.trans h1)
  · exact hY _ (hw j hj) (hne0 j hj) hja

theorem sel_ker (hm : 5 ≤ m) (D : Matrix (Fin 2) (Fin m) K) (a : Fin m → K) (ha : a ≠ 0) :
    ∃ x, D *ᵥ x = 0 ∧ x ≠ 0 ∧ x ≠ a := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin D)
  have h1 : Module.finrank K (LinearMap.range (Matrix.mulVecLin D)) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin D))
    simpa using this
  have h2 : Module.finrank K (Fin m → K) = m := by simp
  have hker : ¬ LinearMap.ker (Matrix.mulVecLin D) ≤ Submodule.span K {a} := by
    intro hle
    have := Submodule.finrank_mono hle
    have h3 : Module.finrank K (Submodule.span K {a}) ≤ 1 := by
      simpa using finrank_span_le_card (R := K) ({a} : Set (Fin m → K))
    omega
  obtain ⟨x, hx, hxa⟩ := SetLike.not_le_iff_exists.mp hker
  refine ⟨x, by simpa using hx, ?_, ?_⟩
  · rintro rfl; exact hxa (Submodule.zero_mem _)
  · rintro rfl; exact hxa (Submodule.mem_span_singleton_self _)

theorem sel_alt (hc : ∀ c : K, c = 0 ∨ c = 1) (h2 : (2 : K) = 0) (hm : 2 ≤ m)
    (F : Matrix (Fin m) (Fin m) K) (hsym : Fᵀ = F) (halt : ∀ x, x ⬝ᵥ (F *ᵥ x) = 0) (hF : F ≠ 0)
    (a b : Fin m → K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x, x ≠ a ∧ Fᵀ *ᵥ x ≠ 0 ∧ Fᵀ *ᵥ x ≠ b := by
  classical
  by_contra H
  push_neg at H
  rw [hsym] at H
  have hdd : ∀ c : K, c + c = 0 := fun c => by linear_combination c * h2
  have hbb : b + b = 0 := by ext i; simp only [Pi.add_apply, Pi.zero_apply]; exact hdd _
  have hS : ∀ x, F *ᵥ x = 0 ∨ F *ᵥ x = b := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      let e0 : Fin m → K := Pi.single ⟨0, by omega⟩ 1
      let e1 : Fin m → K := Pi.single ⟨1, by omega⟩ 1
      have he : ∀ e : Fin m → K, e ≠ 0 → e ≠ x → F *ᵥ (x + e) = 0 ∨ F *ᵥ (x + e) = b →
          F *ᵥ x = 0 ∨ F *ᵥ x = b := by
        intro e he0 hex h
        have h1 : F *ᵥ e = 0 ∨ F *ᵥ e = b := by
          by_cases h' : F *ᵥ e = 0
          · exact Or.inl h'
          · exact Or.inr (H e hex h')
        rw [Matrix.mulVec_add] at h
        have hnb : -b = b := neg_eq_of_add_eq_zero_right hbb
        rcases h1 with h1 | h1 <;> rcases h with h | h <;> rw [h1] at h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (by simpa using h)
        · exact Or.inr (by rw [eq_neg_of_add_eq_zero_left h, hnb])
        · exact Or.inl (by simpa using h)
      have he0 : e0 ≠ 0 := fun h => by
        have := congrFun h ⟨0, by omega⟩; simp [e0] at this
      have he1 : e1 ≠ 0 := fun h => by
        have := congrFun h ⟨1, by omega⟩; simp [e1] at this
      have hne : e0 ≠ e1 := fun h => by
        have := congrFun h ⟨0, by omega⟩; simp [e0, e1, Pi.single_apply] at this
      have hx' : ∀ e, e ≠ 0 → e ≠ x → F *ᵥ (x + e) = 0 ∨ F *ᵥ (x + e) = b := by
        intro e he0 hex
        by_cases h' : F *ᵥ (x + e) = 0
        · exact Or.inl h'
        · exact Or.inr (H _ (fun h => he0 (by simpa using h)) h')
      by_cases h : e0 = x
      · exact he e1 he1 (fun h' => hne (h.trans h'.symm)) (hx' e1 he1 (fun h' => hne (h.trans h'.symm)))
      · exact he e0 he0 h (hx' e0 he0 h)
    · by_cases h' : F *ᵥ x = 0
      · exact Or.inl h'
      · exact Or.inr (H x hxa h')
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra h; push_neg at h; exact hb (funext h)
  have hbi : b i = 1 := (hc _).resolve_left hi
  have hz : Pi.single i (1 : K) ⬝ᵥ b = 1 := by simp [single_dotProduct, hbi]
  have hFb : ∀ x, x ⬝ᵥ b = 1 → F *ᵥ x = 0 := by
    intro x hx
    rcases hS x with h | h
    · exact h
    · exfalso; have := halt x; rw [h, hx] at this; exact one_ne_zero this
  obtain ⟨x0, hx0⟩ : ∃ x0, F *ᵥ x0 ≠ 0 := by
    by_contra h; push_neg at h; apply hF
    ext r c
    have := congrFun (h (Pi.single c 1)) r
    simpa [Matrix.mulVec_single_one] using this
  have hx0b : F *ᵥ x0 = b := (hS x0).resolve_left hx0
  have hx00 : x0 ⬝ᵥ b = 0 := by rw [← hx0b]; exact halt x0
  have h3 : (x0 + Pi.single i (1 : K)) ⬝ᵥ b = 1 := by rw [add_dotProduct, hx00, hz, zero_add]
  have h4 := hFb _ h3
  have h5 := hFb _ hz
  rw [Matrix.mulVec_add, h5, add_zero] at h4
  exact hx0 h4

end CFSG.LeanEval.Ore.OmegaMinus
