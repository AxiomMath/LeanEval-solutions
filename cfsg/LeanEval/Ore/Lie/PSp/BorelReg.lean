module

public import LeanEval.Ore.Lie.PSp.Large
public import LeanEval.Ore.Lie.PSp.Borel

public section

namespace CFSG.LeanEval.Ore.PSpTorus

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K] [Finite K] {l : Fin n → K}

/-- the diagonal of the torus element -/
@[expose] def tt (l : Fin n → K) : Fin n ⊕ Fin n → K := Sum.elim l (fun i => (l i)⁻¹)

lemma dm_eq_diag (l : Fin n → K) : dm l = Matrix.diagonal (tt l) := by
  simp only [dm, tt, Matrix.fromBlocks_diagonal]

lemma dm_inv_eq_diag (l : Fin n → K) :
    dm (fun i => (l i)⁻¹) = Matrix.diagonal (fun a => (tt l a)⁻¹) := by
  rw [dm_eq_diag]
  congr 1
  ext a
  rcases a with a | a <;> simp [tt]

lemma coe_conj (hl : ∀ i, l i ≠ 0) (g : StatedSp n K) :
    (((Hel hl * g * (Hel hl)⁻¹ : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      Matrix.diagonal (tt l) * (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) * Matrix.diagonal (fun a => (tt l a)⁻¹) := by
  rw [Hel_inv]
  rw [← dm_eq_diag, ← dm_inv_eq_diag]
  rfl

lemma conj_entry (hl : ∀ i, l i ≠ 0) (g : StatedSp n K) (a b : Fin n ⊕ Fin n) :
    (((Hel hl * g * (Hel hl)⁻¹ : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) a b =
      tt l a * (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) a b * (tt l b)⁻¹ := by
  rw [coe_conj hl]
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

lemma tt_ne_zero (hl : ∀ i, l i ≠ 0) (a : Fin n ⊕ Fin n) : tt l a ≠ 0 := by
  rcases a with a | a <;> simp [tt, hl a]

lemma tt_inj (hl : ∀ i, l i ≠ 0) (hd : ∀ i j, i ≠ j → l i ≠ l j) (hll : ∀ i j, l i * l j ≠ 1)
    {a b : Fin n ⊕ Fin n} (hab : a ≠ b) : tt l a ≠ tt l b := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [tt, Sum.elim_inl, Sum.elim_inr]
  · exact hd a b (fun h => hab (by rw [h]))
  · intro h
    apply hll a b
    have := hl b
    field_simp at h
    simpa [mul_comm] using h
  · intro h
    apply hll b a
    have := hl a
    field_simp at h
    simpa [mul_comm] using h.symm
  · intro h
    exact hd a b (fun h' => hab (by rw [h'])) (inv_injective h)

lemma Hel_norm_U (hl : ∀ i, l i ≠ 0) {g : StatedSp n K} (hg : g ∈ BorelU n K) :
    Hel hl * g * (Hel hl)⁻¹ ∈ BorelU n K := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [conj_entry hl, hg.1 a b hab]; simp
  · rw [conj_entry hl, hg.2 a]; simp [tt_ne_zero hl a]

lemma Hel_norm_V (hl : ∀ i, l i ≠ 0) {g : StatedSp n K} (hg : g ∈ BorelV n K) :
    Hel hl * g * (Hel hl)⁻¹ ∈ BorelV n K := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [conj_entry hl, hg.1 a b hab]; simp
  · rw [conj_entry hl, hg.2 a]; simp [tt_ne_zero hl a]

lemma Hel_cent {hl : ∀ i, l i ≠ 0} (hd : ∀ i j, i ≠ j → l i ≠ l j) (hll : ∀ i j, l i * l j ≠ 1)
    {g : StatedSp n K}
    (hdiag : ∀ a, (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) a a = 1)
    (hc : Hel hl * g = g * Hel hl) : g = 1 := by
  have hc' : Hel hl * g * (Hel hl)⁻¹ = g := by rw [hc]; group
  apply Subtype.ext; apply Units.ext
  ext a b
  have e := conj_entry hl g a b
  rw [hc'] at e
  by_cases hab : a = b
  · subst hab; simp [hdiag a]
  · have hne := tt_inj hl hd hll hab
    have h0 := tt_ne_zero hl b
    have hz : (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) a b = 0 := by
      by_contra hnz
      apply hne
      field_simp at e
      exact e.symm
    rw [hz]; simp [Matrix.one_apply_ne hab]

end CFSG.LeanEval.Ore.PSpTorus
