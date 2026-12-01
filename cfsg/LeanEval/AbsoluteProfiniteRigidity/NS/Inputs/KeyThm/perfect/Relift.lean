module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic

/-! # Perfect case: re-lifting the `z`'s so that the direction elements are prescribed modulo `N` -/

public section

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

theorem tau_congr {L : ℕ} (u z z' : Fin L → G) (k : Fin L)
    (h : ∀ l : Fin L, l < k → z l = z' l) : tau u z k = tau u z' k := by
  unfold tau
  congr 3
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_ofFn]
    have hik : i < (k : ℕ) := by
      simpa using hi1
    rw [h ⟨i, by omega⟩ hik]

theorem dirElt_congr {L : ℕ} (u z z' : Fin L → G) (k : Fin L)
    (h : ∀ l : Fin L, l < k → z l = z' l) (hk : z k = z' k) : dirElt u z k = dirElt u z' k := by
  unfold dirElt
  rw [tau_congr u z z' k h, hk]

theorem tau_map {G' : Type u} [Group G'] {L : ℕ} (f : G →* G') (u z : Fin L → G) (j : Fin L) :
    f (tau u z j) = tau (f ∘ u) (f ∘ z) j := by
  unfold tau
  rw [map_mul, map_inv, map_list_prod, List.map_take, List.map_ofFn]
  simp [Function.comp_def, pcomm_map]

/-- Prescribing the direction elements: if `w j ≡ dirElt u z j` modulo the kernel of `f`, there is
`z'` with `dirElt u z' = w` and `z' ≡ z`. -/
theorem relift {G' : Type u} [Group G'] {L : ℕ} (f : G →* G') (u z w : Fin L → G)
    (hw : ∀ j, f (w j) = f (dirElt u z j)) :
    ∃ z' : Fin L → G, (∀ j, dirElt u z' j = w j) ∧ ∀ j, f (z' j) = f (z j) := by
  have key : ∀ k : ℕ, k ≤ L → ∃ z' : Fin L → G, ∀ j : Fin L, (j : ℕ) < k →
      dirElt u z' j = w j ∧ f (z' j) = f (z j) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨z, fun j hj => absurd hj (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨z', hz'⟩ := ih (by omega)
      let jk : Fin L := ⟨k, by omega⟩
      let τ : G := tau u z' jk
      refine ⟨Function.update z' jk (τ * w jk * τ⁻¹), ?_⟩
      have hagree : ∀ l : Fin L, l < jk →
          Function.update z' jk (τ * w jk * τ⁻¹) l = z' l := by
        intro l hl
        exact Function.update_of_ne (ne_of_lt hl) _ _
      have htau : tau u (Function.update z' jk (τ * w jk * τ⁻¹)) jk = τ :=
        (tau_congr u _ _ jk hagree)
      intro i hi
      by_cases hik : i = jk
      · rw [hik]
        have h1 : dirElt u (Function.update z' jk (τ * w jk * τ⁻¹)) jk = w jk := by
          unfold dirElt
          rw [htau, Function.update_self]
          simp only [pconj]; group
        refine ⟨h1, ?_⟩
        rw [Function.update_self]
        have hτ : f τ = f (tau u z jk) := by
          show f (tau u z' jk) = _
          rw [tau_map, tau_map]
          exact tau_congr (f ∘ u) _ _ jk (fun l hl => (hz' l hl).2)
        rw [map_mul, map_mul, map_inv, hτ, hw jk]
        simp only [dirElt, pconj, map_mul, map_inv]
        group
      · have hik' : (i : ℕ) < k := by
          have : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
          omega
        obtain ⟨h1, h2⟩ := hz' i hik'
        rw [Function.update_of_ne hik]
        refine ⟨?_, h2⟩
        rw [← h1]
        apply dirElt_congr
        · intro l hl
          exact hagree l (lt_of_lt_of_le hl (by
            show (i : ℕ) ≤ k
            omega))
        · exact Function.update_of_ne hik _ _
  obtain ⟨z', hz'⟩ := key L le_rfl
  exact ⟨z', fun j => (hz' j j.2).1, fun j => (hz' j j.2).2⟩

end NikolovSegal.KeyThm
