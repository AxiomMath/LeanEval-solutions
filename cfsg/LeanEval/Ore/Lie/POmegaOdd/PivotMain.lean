module

public import LeanEval.Ore.Lie.POmegaOdd.PivotStep
public import LeanEval.Ore.Lie.POmegaOdd.PivotTrans
public import LeanEval.Ore.Lie.POmegaOdd.PivotScalar

/-!
# Pivot existence: assembly from the one-step lemma, transitivity and the scalar lemma
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K] {n : ℕ}

theorem act_zero (g : GL (Ix n) K) : act g 0 = 0 := by simp [act]

theorem exists_pivot_core (h2 : (2 : K) ≠ 0) {g : GL (Ix (n + 1)) K}
    (hg : g ∈ IsoGrp (StatedQuadOdd (n + 1) K))
    (hdet : (g : Matrix (Ix (n + 1)) (Ix (n + 1)) K).det = 1)
    (hstep : ∀ h₂ ∈ IsoGrp (StatedQuadOdd (n + 1) K),
      (∃ h ∈ IsoGrp (StatedQuadOdd (n + 1) K), pivotVal (h₂⁻¹ * g * h₂) h = 1) ∨
        (∀ b, b ≠ .inl 0 → act (h₂⁻¹ * g * h₂) (e1 n) b = 0)) :
    ∃ h ∈ IsoGrp (StatedQuadOdd (n + 1) K), pivotVal g h = 1 := by
  by_cases hG : ∀ v : Ix (n + 1) → K, StatedQuadOdd (n + 1) K v = 0 → ∃ c : K, act g v = c • v
  · refine ⟨1, Subgroup.one_mem _, ?_⟩
    rw [pivotVal_one, act_e1_of_singular_lines h2 hg hG hdet, Bf_e1_f1]
  · push Not at hG
    obtain ⟨v, hv, hne⟩ := hG
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hne 0 (by rw [act_zero, smul_zero])
    obtain ⟨h₂, hh₂, hh₂e⟩ := exists_act_e1_of_singular h2 v hv hv0
    have hcomm : ∀ x, act g (act h₂ x) = act h₂ (act (h₂⁻¹ * g * h₂) x) := by
      intro x
      rw [← act_mul, ← act_mul, show h₂ * (h₂⁻¹ * g * h₂) = g * h₂ by group]
    rcases hstep h₂ hh₂ with ⟨h₁, hh₁, hp⟩ | hzero
    · refine ⟨h₂ * h₁, Subgroup.mul_mem _ hh₂ hh₁, ?_⟩
      unfold pivotVal at hp ⊢
      rw [act_mul, act_mul, hcomm, Bf_act_of_mem hh₂]
      exact hp
    · exfalso
      obtain ⟨c, hc⟩ : ∃ c, c = act (h₂⁻¹ * g * h₂) (e1 n) (.inl 0) := ⟨_, rfl⟩
      refine hne c ?_
      have : act (h₂⁻¹ * g * h₂) (e1 n) = c • e1 n := by
        ext b
        by_cases hb : b = .inl 0
        · subst hb; simp [e1, hc]
        · rw [hzero b hb]; simp [e1, Pi.single_apply, hb]
      rw [← hh₂e, hcomm, this, act_smul]

end CFSG.LeanEval.Ore
