module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralRemainderPowers
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralFull

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSpectralRemainderLoss
open Complex Real

/-- The true spectral transform remainder, including its independent complementary tail,
has arbitrary conductor saving with the fixed height exponent four. All finite terms remain. -/
theorem exists_bound (l m : ℕ) {κ B : ℝ} (hκ : 0<κ) :
    ∃ N : ℕ, ∃ K : ℝ, 0<K ∧
      ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1≤q → 1≤T → 0<y₁ → 0<y₂ → T^2*(q:ℝ)^κ≤x →
      ‖(y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
        (fun y₂ => iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂ -
        CoshSpectralLocalized.main χ N l m T y₁ y₂ x‖ ≤ K*T^4*(q:ℝ)^(-B) := by
  obtain ⟨N,hN⟩ := SpectralRemainderPowers.exists_order (B := B) hκ
  obtain ⟨C,D,hC,hD,hb⟩ := CoshSpectralFull.exists_mixed_remainder_bound N N l m
  refine ⟨N,C+D,add_pos hC hD,?_⟩
  intro q χ T y₁ y₂ x hq hT hy₁ hy₂ hx
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hx1 := (SpectralRemainderPowers.ratio_bound hq1 hT hκ.le hx).1
  apply (hb χ T y₁ y₂ x hT hy₁ hy₂ (zero_lt_one.trans_le hx1)).trans
  have hs := SpectralRemainderPowers.stationary_bound N hq1 hT hκ.le hx
  have ht := SpectralRemainderPowers.tail_bound N hq1 hT hκ.le hx
  have hp := SpectralRemainderPowers.saving hq1 hN
  calc
    _ ≤ C*(T^4*(q:ℝ)^(-κ*(N:ℝ)))+D*(T^4*(q:ℝ)^(-κ*(N:ℝ))) := by
      exact add_le_add (by convert mul_le_mul_of_nonneg_left hs hC.le using 1; ring)
        (by convert mul_le_mul_of_nonneg_left ht hD.le using 1; ring)
    _ = (C+D)*T^4*(q:ℝ)^(-κ*(N:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end DirichletWeylBound.ActualSpectralRemainderLoss
