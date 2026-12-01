module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Words

set_option maxSynthPendingDepth 3

/-!
# Phase leaf L4: the recursion for `κ` (`kappaW`)

`kappaW N w = (ρ(w) δ₀)(0)`; for `w = T^k S w₁` one has
`κ(w) = κ(w₁) · ∑_t tPhase(t)^(a₁ C₁)` (`kappaW_cons`), see BLUEPRINT-POS-PHASE.md §4 (L4).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
  TernaryThetaRectangularVectorPhase

namespace Weil

variable {N : ℕ} [NeZero N]

/-- The word `T^k` (`T⁻¹` repeated `-k` times for negative `k`). -/
def tpow (k : ℤ) : List Letter :=
  if 0 ≤ k then List.replicate k.toNat Letter.tL else List.replicate (-k).toNat Letter.tiL

lemma wordRho_append (u v : List Letter) (U : Residues (width N) (period N) → ℂ) :
    wordRho N (u ++ v) U = wordRho N u (wordRho N v U) := by
  induction u with
  | nil => rfl
  | cons l u ih => simp only [List.cons_append, wordRho, LinearMap.comp_apply, ih]

lemma tph_zero : tph N 0 = 1 := (wq N).t_zero

lemma wordRho_tpow_apply_zero (k : ℤ) (U : Residues (width N) (period N) → ℂ) :
    wordRho N (tpow k) U 0 = U 0 := by
  have h1 : ∀ (n : ℕ) (U : Residues (width N) (period N) → ℂ), wordRho N (List.replicate n
      Letter.tL) U 0 = U 0 := by
    intro n
    induction n with
    | zero => intro U; rfl
    | succ n ih =>
      intro U
      rw [List.replicate_succ]
      change (T N (wordRho N (List.replicate n Letter.tL) U)) 0 = _
      change tph N 0 * (wordRho N (List.replicate n Letter.tL) U) 0 = _
      rw [tph_zero, one_mul, ih]
  have h2 : ∀ (n : ℕ) (U : Residues (width N) (period N) → ℂ), wordRho N (List.replicate n
      Letter.tiL) U 0 = U 0 := by
    intro n
    induction n with
    | zero => intro U; rfl
    | succ n ih =>
      intro U
      rw [List.replicate_succ]
      change (Tinv N (wordRho N (List.replicate n Letter.tiL) U)) 0 = _
      change (tph N 0)⁻¹ * (wordRho N (List.replicate n Letter.tiL) U) 0 = _
      rw [tph_zero, inv_one, one_mul, ih]
  unfold tpow
  split_ifs
  · exact h1 _ _
  · exact h2 _ _

lemma S_apply_zero (U : Residues (width N) (period N) → ℂ) : S N U 0 = ∑ t, U t := by
  change ∑ s, sPhase (width N) (period N) 0 s * U s = _
  refine Finset.sum_congr rfl fun s _ => ?_
  have := (wq N).s_zero_left s
  change sPhase (width N) (period N) 0 s = 1 at this
  rw [this, one_mul]

/-- Base case: `κ(S) = 1`. -/
lemma kappaW_sL : kappaW N [Letter.sL] = 1 := by
  unfold kappaW
  change S N (wordRho N [] (Pi.single 0 1)) 0 = 1
  rw [S_apply_zero]
  simp [wordRho]

/-- **(L4)** The `κ`-recursion: `κ(T^k S w₁) = κ(w₁) · ∑_t tPhase(t)^(a₁ C₁)` whenever `c₁ C₁ ≡ 1`
modulo `kernelLevel N` (`a₁ = (w₁)₀₀`, `c₁ = (w₁)₁₀`). -/
theorem kappaW_cons (k : ℤ) (w1 : List Letter) (C1 : ℤ)
    (hC1 : (kernelLevel N : ℤ) ∣ (wordMat w1) 1 0 * C1 - 1) :
    kappaW N (tpow k ++ Letter.sL :: w1) =
      kappaW N w1 * ∑ t : Residues (width N) (period N), tph N t ^ ((wordMat w1) 0 0 * C1) := by
  have hdet : (wordMat w1) 0 0 * (wordMat w1) 1 1 - (wordMat w1) 0 1 * (wordMat w1) 1 0 = 1 := by
    have := (wordMat w1).det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  obtain ⟨κ0, hκ0, hκ⟩ := (wq N).kernel_of_word (X := wordRho N w1) hdet (wordSign_mul_self w1) hC1
    (wordRho_intertwines w1)
  have hk : kappaW N w1 = κ0 := hκ0.symm
  unfold kappaW at hk ⊢
  rw [wordRho_append, wordRho_tpow_apply_zero]
  change S N (wordRho N w1 (Pi.single 0 1)) 0 = _
  rw [S_apply_zero, hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hκ]
  rw [Finset.sum_eq_single (0 : Residues (width N) (period N))]
  · simp only [Pi.single_eq_same, mul_one, Heis.QuadData.kern, (wq N).s_zero_right, (wq N).t_zero,
      one_zpow, mul_one]
    rfl
  · intro s _ hs; simp [hs]
  · simp

end Weil
end DirichletWeylBound.POS.Equiv
