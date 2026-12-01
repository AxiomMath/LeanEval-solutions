module

public import LeanEval.Ore.Lie.POmegaOdd.PivotCore

/-!
# An isometry preserving every singular line is `±1`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K] {n : ℕ}

theorem Q_single_inl (j : Fin n) : StatedQuadOdd n K (Pi.single (.inl j) 1) = 0 := by
  simp [StatedQuadOdd, Pi.single_apply]

theorem Q_single_inr_inl (j : Fin n) : StatedQuadOdd n K (Pi.single (.inr (.inl j)) 1) = 0 := by
  simp [StatedQuadOdd, Pi.single_apply]

theorem Bf_single_single_inl_inl (j k : Fin n) :
    Bf (Pi.single (.inl j) 1 : Ix n → K) (Pi.single (.inl k) 1) = 0 := by
  simp [Bf, Pi.single_apply]

theorem Bf_single_single_inl_inr (j k : Fin n) :
    Bf (Pi.single (.inl j) 1 : Ix n → K) (Pi.single (.inr (.inl k)) 1) = if j = k then 1 else 0 := by
  simp [Bf, Pi.single_apply, eq_comm]

theorem scalar_e1 (h2 : (2 : K) ≠ 0) {g : GL (Ix (n + 1)) K}
    (hg : g ∈ IsoGrp (StatedQuadOdd (n + 1) K))
    (H : ∀ v : Ix (n + 1) → K, StatedQuadOdd (n + 1) K v = 0 → ∃ c : K, act g v = c • v) :
    ∃ c : K, c * c = 1 ∧ ∀ b : Ix (n + 1), act g (Pi.single b 1) = c • Pi.single b 1 := by
  obtain ⟨l, hl⟩ := H (e1 n) Q_e1
  obtain ⟨m, hm⟩ := H (f1 n) Q_f1
  have hlm : l * m = 1 := by
    have := Bf_act_of_mem hg (e1 n) (f1 n)
    rw [hl, hm, Bf_smul_left, Bf_smul_right, Bf_e1_f1] at this
    linear_combination this
  have hm0 : m ≠ 0 := fun h => by simp [h] at hlm
  -- the vectors `e₁ ± z - f₁`
  obtain ⟨ν, hν⟩ := H (vec3 0 1 (-1) 1) (by rw [Q_vec3]; ring)
  obtain ⟨ρ, hρ⟩ := H (vec3 0 1 (-1) (-1)) (by rw [Q_vec3]; ring)
  have hdec : ∀ s t u : K, vec3 (0 : Fin (n + 1)) s t u =
      s • e1 n + t • f1 n + u • Pi.single (.inr (.inr ())) 1 := by
    intro s t u
    ext (i | i | ⟨⟩) <;> simp [vec3, e1, f1, Pi.single_apply]
  have hact : ∀ s t u : K, act g (vec3 (0 : Fin (n + 1)) s t u) =
      (s * l) • e1 n + (t * m) • f1 n + u • act g (Pi.single (.inr (.inr ())) 1) := by
    intro s t u
    rw [hdec, act_add, act_add, act_smul, act_smul, act_smul, hl, hm, smul_smul, smul_smul]
  rw [hact] at hν hρ
  set gz := act g (Pi.single (.inr (.inr ())) 1 : Ix (n + 1) → K) with hgz
  have eν := fun b => congrFun hν b
  have eρ := fun b => congrFun hρ b
  have c0 := eν (.inl 0)
  have c0' := eρ (.inl 0)
  have c1 := eν (.inr (.inl 0))
  have c1' := eρ (.inr (.inl 0))
  have c2 := eν (.inr (.inr ()))
  have c2' := eρ (.inr (.inr ()))
  simp [vec3, e1, f1] at c0 c0' c1 c1' c2 c2'
  have hνρ : ν = ρ := by rw [← c2, ← c2']
  have hlν : l = ν := by
    have : 2 * l = 2 * ν := by linear_combination c0 + c0' - hνρ
    exact mul_left_cancel₀ h2 this
  have hmν : m = ν := by
    have : 2 * m = 2 * ν := by linear_combination -c1 - c1' - hνρ
    exact mul_left_cancel₀ h2 this
  have hml : m = l := by rw [hmν, hlν]
  have hl2 : l * l = 1 := by rw [hml] at hlm; exact hlm
  have hgz0 : gz = l • Pi.single (.inr (.inr ())) 1 := by
    ext b
    have e := eν b
    rcases b with i | i | ⟨⟩
    · by_cases hi : i = 0
      · subst hi
        simp [vec3, e1, f1]
        linear_combination c0 - hlν
      · simp [vec3, e1, f1, hi, Ne.symm hi] at e ⊢
        exact e
    · by_cases hi : i = 0
      · subst hi
        simp [vec3, e1, f1]
        linear_combination c1 + hmν
      · simp [vec3, e1, f1, hi, Ne.symm hi] at e ⊢
        exact e
    · simp [vec3, e1, f1] at e ⊢
      linear_combination c2 - hlν
  have hpair : ∀ b' : Ix (n + 1), b' ≠ .inl 0 →
      StatedQuadOdd (n + 1) K (e1 n + Pi.single b' 1) = 0 →
      Bf (Pi.single b' 1 : Ix (n + 1) → K) (f1 n) = 0 →
      act g (Pi.single b' 1) = l • Pi.single b' 1 := by
    intro b' hb' hQ hB
    obtain ⟨α, hα⟩ := H _ hQ
    rw [act_add, hl] at hα
    have hge : act g (Pi.single b' 1) = α • (e1 n + Pi.single b' 1) - l • e1 n := by
      rw [← hα]; abel
    have hiso := Bf_act_of_mem hg (Pi.single b' 1) (f1 n)
    rw [hm, hge, hB, Bf_smul_right] at hiso
    have h0 : (α • (e1 n + Pi.single b' 1) - l • e1 n : Ix (n + 1) → K) (.inl 0) = α - l := by
      simp [e1, Pi.single_apply, Ne.symm hb']
    rw [Bf_f1_right, h0] at hiso
    have : α = l := by
      have := (mul_eq_zero.1 hiso).resolve_left hm0
      linear_combination this
    rw [hge, this]; module
  refine ⟨l, hl2, ?_⟩
  rintro (j | j | ⟨⟩)
  · by_cases hj : j = 0
    · subst hj; exact hl
    · refine hpair _ (fun h => hj (by simpa using h)) ?_ ?_
      · rw [Q_add, Q_e1, Q_single_inl, Bf_e1_left]; simp [Pi.single_apply]
      · rw [Bf_f1_right]; simp [Pi.single_apply, Ne.symm hj]
  · by_cases hj : j = 0
    · subst hj; have h := hm; rw [hml] at h; exact h
    · refine hpair _ (fun h => by cases h) ?_ ?_
      · rw [Q_add, Q_e1, Q_single_inr_inl, Bf_e1_left]; simp [Pi.single_apply, Ne.symm hj]
      · rw [Bf_f1_right]; simp [Pi.single_apply]
  · exact hgz0

/-- If an isometry with `det = 1` preserves every singular line then it fixes `e₁`. -/
theorem act_e1_of_singular_lines (h2 : (2 : K) ≠ 0) {g : GL (Ix (n + 1)) K}
    (hg : g ∈ IsoGrp (StatedQuadOdd (n + 1) K))
    (H : ∀ v : Ix (n + 1) → K, StatedQuadOdd (n + 1) K v = 0 → ∃ c : K, act g v = c • v)
    (hdet : (g : Matrix (Ix (n + 1)) (Ix (n + 1)) K).det = 1) : act g (e1 n) = e1 n := by
  obtain ⟨c, hc2, hb⟩ := scalar_e1 h2 hg H
  have hmat : (g : Matrix (Ix (n + 1)) (Ix (n + 1)) K) = c • (1 : Matrix _ _ K) := by
    ext a b
    rw [entry_eq_act, hb]
    simp [Matrix.one_apply, Pi.single_apply]
  rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  have hcard : Fintype.card (Ix (n + 1)) = 2 * n + 3 := by
    simp [Ix]; ring
  rw [hcard] at hdet
  have : c = 1 := by
    have h3 : c ^ (2 * n + 3) = c * (c * c) ^ (n + 1) := by ring
    rw [h3, hc2, one_pow, mul_one] at hdet
    exact hdet
  have h := hb (.inl 0)
  rw [this, one_smul] at h
  exact h

end CFSG.LeanEval.Ore
