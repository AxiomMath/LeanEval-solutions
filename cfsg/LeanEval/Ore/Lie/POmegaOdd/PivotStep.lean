module

public import LeanEval.Ore.Lie.POmegaOdd.PivotCore

/-!
# Pivot existence: one step.  Either some `E(e₁,w)`-conjugate has pivot `1`, or `g e₁ ∈ K e₁`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

theorem Q_expand_W {m : ℕ} (a : Ix (m + 1) → K)
    (hW : ∀ j : Fin (m + 1), j ≠ 0 → a (.inl j) = 0) (hz : a (.inr (.inr ())) = 0) :
    StatedQuadOdd (m + 1) K a = a (.inl 0) * a (.inr (.inl 0)) := by
  unfold StatedQuadOdd
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [hz]; ring
  · intro j _ hj; rw [hW j hj]; ring
  · simp

theorem step_ge2 (h2 : (2 : K) ≠ 0) {m : ℕ} {g : GL (Ix (m + 2)) K}
    (hQa : StatedQuadOdd (m + 2) K (act g (e1 (m + 1))) = 0) :
    (∃ h ∈ IsoGrp (StatedQuadOdd (m + 2) K), pivotVal g h = 1) ∨
      (∀ b, b ≠ .inl 0 → act g (e1 (m + 1)) b = 0) := by
  have key : ∀ (k : Fin (m + 2)) (s t u : K), (k ≠ 0 ∨ (s = 0 ∧ t = 0)) →
      Bf (act g (e1 (m + 1))) (f1 (m + 1)) + (act g (e1 (m + 1)) (.inl k) * t +
        act g (e1 (m + 1)) (.inr (.inl k)) * s + 2 * (act g (e1 (m + 1)) (.inr (.inr ())) * u)) -
        (s * t + u ^ 2) * Bf (act g (e1 (m + 1))) (e1 (m + 1)) = 1 →
      ∃ h ∈ IsoGrp (StatedQuadOdd (m + 2) K), pivotVal g h = 1 :=
    fun k s t u hk heq => exists_pivot_of_vec3 k s t u hk heq
  have hp := Bf_f1_right (m + 1) (act g (e1 (m + 1)) : Ix (m + 2) → K)
  have hc := Bf_e1_right (m + 1) (act g (e1 (m + 1)) : Ix (m + 2) → K)
  generalize act g (e1 (m + 1)) = a at *
  have hk0 : (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
  by_cases H1 : ∃ j : Fin (m + 2), j ≠ 0 ∧ a (.inl j) ≠ 0
  · obtain ⟨j, hj, hne⟩ := H1
    left
    refine key j 0 ((1 - a (.inl 0)) / a (.inl j)) 0 (Or.inl hj) ?_
    rw [hp, hc]
    field_simp
    ring
  by_cases H2 : ∃ j : Fin (m + 2), j ≠ 0 ∧ a (.inr (.inl j)) ≠ 0
  · obtain ⟨j, hj, hne⟩ := H2
    left
    refine key j ((1 - a (.inl 0)) / a (.inr (.inl j))) 0 0 (Or.inl hj) ?_
    rw [hp, hc]
    field_simp
    ring
  by_cases H3 : a (.inr (.inr ())) ≠ 0
  · left
    push Not at H1 H2
    refine key (Fin.succ 0) ((1 - a (.inl 0)) / (2 * a (.inr (.inr ()))))
      (-((1 - a (.inl 0)) / (2 * a (.inr (.inr ()))))) ((1 - a (.inl 0)) / (2 * a (.inr (.inr ()))))
      (Or.inl hk0) ?_
    rw [hp, hc, H1 _ hk0, H2 _ hk0]
    field_simp
    ring
  push Not at H1 H2 H3
  by_cases hc0 : a (.inr (.inl 0)) = 0
  · right
    rintro (j | j | ⟨⟩) hb
    · exact H1 j (fun h => hb (by rw [h]))
    · by_cases hj : j = 0
      · subst hj; exact hc0
      · exact H2 j hj
    · exact H3
  · left
    have hQ' := Q_expand_W a H1 H3
    rw [hQa] at hQ'
    have hp0 : a (.inl 0) = 0 := by
      rcases mul_eq_zero.1 hQ'.symm with h | h
      · exact h
      · exact absurd h hc0
    refine key (Fin.succ 0) 1 (-(a (.inr (.inl 0)))⁻¹) 0 (Or.inl hk0) ?_
    rw [hp, hc, H1 _ hk0, H2 _ hk0, hp0, H3]
    field_simp
    ring

theorem step_rank1 {g : GL (Ix 1) K}
    (hQa : StatedQuadOdd 1 K (act g (e1 0)) = 0)
    (hS : Bf (act g (e1 0)) (e1 0) ≠ 0 → IsSquare (-Bf (act g (e1 0)) (e1 0))) :
    (∃ h ∈ IsoGrp (StatedQuadOdd 1 K), pivotVal g h = 1) ∨
      (∀ b, b ≠ .inl 0 → act g (e1 0) b = 0) := by
  have key : ∀ (u : K),
      Bf (act g (e1 0)) (f1 0) + (act g (e1 0) (.inl 0) * 0 +
        act g (e1 0) (.inr (.inl 0)) * 0 + 2 * (act g (e1 0) (.inr (.inr ())) * u)) -
        (0 * 0 + u ^ 2) * Bf (act g (e1 0)) (e1 0) = 1 →
      ∃ h ∈ IsoGrp (StatedQuadOdd 1 K), pivotVal g h = 1 :=
    fun u heq => exists_pivot_of_vec3 0 0 0 u (Or.inr ⟨rfl, rfl⟩) heq
  have hp := Bf_f1_right 0 (act g (e1 0) : Ix 1 → K)
  have hc := Bf_e1_right 0 (act g (e1 0) : Ix 1 → K)
  generalize act g (e1 0) = a at *
  have hQ' : a (.inl 0) * a (.inr (.inl 0)) + a (.inr (.inr ())) ^ 2 = 0 := by
    rw [← hQa]; unfold StatedQuadOdd; simp
  by_cases hc0 : a (.inr (.inl 0)) = 0
  · right
    have hz : a (.inr (.inr ())) = 0 := by
      rw [hc0] at hQ'; simpa using hQ'
    rintro (j | j | ⟨⟩) hb
    · exact absurd (by rw [Fin.fin_one_eq_zero j]) hb
    · rw [Fin.fin_one_eq_zero j]; exact hc0
    · exact hz
  · left
    obtain ⟨σ, hσ⟩ := hS (by rw [hc]; exact hc0)
    rw [hc] at hσ
    refine key ((a (.inr (.inr ())) + σ) / a (.inr (.inl 0))) ?_
    rw [hp, hc]
    field_simp
    linear_combination hQ' + hσ

end CFSG.LeanEval.Ore
