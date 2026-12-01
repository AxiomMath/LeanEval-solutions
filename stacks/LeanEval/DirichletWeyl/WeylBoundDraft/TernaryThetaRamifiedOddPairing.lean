module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddPairing
open Matrix UpperHalfPlane TernaryThetaRamifiedOddFinite
open TernaryThetaRamifiedOddRegularity TernaryThetaInvariant CuspCompactCore Set
open TernaryThetaCuspPairing (height_bounds polynomial_exp_bound)
open scoped MatrixGroups

variable {q : ℕ} [NeZero q]

/-- Antilinear in the Maass vector, with the actual theta phase and (Im τ)^(3/2) unchanged. -/
def pairing (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z τ : ℍ) : ℂ :=
  star (F z)*TernaryThetaRamifiedOddFinite.normalized χ z τ

lemma continuous_pairing (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F) :
    Continuous (fun p : ℍ×ℍ => pairing χ F p.1 p.2) := by
  unfold pairing
  exact (hF.comp continuous_fst).star.mul (continuous_normalized χ)

lemma continuous_translated_pairing (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (σ : SL(2,ℤ)) :
    Continuous (fun p : ℍ×ℍ => pairing χ F (σ • p.1) p.2) := by
  apply (continuous_pairing χ F hF).comp (f:=fun p : ℍ×ℍ => (σ • p.1,p.2))
  simp_rw [←realMatrix_smul]
  exact ((continuous_const_smul (realMatrix σ)).comp continuous_fst).prodMk continuous_snd

omit [NeZero q] in
lemma norm_pairing (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z τ : ℍ) :
    ‖pairing χ F z τ‖=‖F z‖*‖TernaryThetaRamifiedOddFinite.normalized χ z τ‖ := by
  simp [pairing]

/-- Actual coset kernel paired with any continuous vector having proved cusp decay is uniformly
bounded over a modular tile and a compact set of τ. The actual Maass vector is specialized below. -/
lemma tile_bound (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (σ : SL(2,ℤ)) {A b Y : ℝ} (hA : 0≤A) (hb : 0<b)
    (hdecay : ∀z : ℍ,Y≤z.im → ‖F (σ • z)‖≤A*Real.exp (-b*z.im))
    {K : Set ℍ} (hK : IsCompact K) :
    ∃B : ℝ,0≤B ∧ ∀z∈ModularGroup.fd,∀τ∈K,‖pairing χ F (σ • z) τ‖≤B := by
  by_cases hne : K.Nonempty
  · obtain ⟨δ,hδ,M,hτ⟩ := height_bounds hK hne
    obtain ⟨C,hC,hθ⟩ := TernaryThetaRamifiedOddRegularity.cusp_normalized_bound χ σ hδ M
    let H := max 1 Y
    obtain ⟨D,hD⟩ := (((truncated_compact H).prod hK).image
      (continuous_translated_pairing χ F hF σ).norm).bddAbove
    let B := max D 0+A*C*((6:ℕ).factorial:ℝ)/b^6
    refine ⟨B,by dsimp [B];positivity,?_⟩
    intro z hz τ hτK
    by_cases hzH : z.im≤H
    · have hd := hD ⟨(z,τ),⟨⟨hz,hzH⟩,hτK⟩,rfl⟩
      apply hd.trans
      dsimp [B]
      exact (le_max_left D 0).trans (le_add_of_nonneg_right (by positivity))
    · have hy : 1≤z.im := (le_max_left 1 Y).trans (le_of_lt (lt_of_not_ge hzH))
      have hY : Y≤z.im := (le_max_right 1 Y).trans (le_of_lt (lt_of_not_ge hzH))
      rw [norm_pairing]
      have ht := hθ z hz.2 hy τ (hτ τ hτK).1 (hτ τ hτK).2
      calc
        _ ≤ (A*Real.exp (-b*z.im))*(C*z.im^6) :=
          mul_le_mul (hdecay z hY) ht (norm_nonneg _) (by positivity)
        _ = (A*C)*(z.im^6*Real.exp (-b*z.im)) := by ring
        _ ≤ (A*C)*(((6:ℕ).factorial:ℝ)/b^6) :=
          mul_le_mul_of_nonneg_left (polynomial_exp_bound hb 6 z.im_pos.le) (mul_nonneg hA hC)
        _ = A*C*((6:ℕ).factorial:ℝ)/b^6 := by ring
        _ ≤ B := le_add_of_nonneg_left (le_max_right D 0)
  · exact ⟨0,le_rfl,fun _ _ τ hτ => False.elim (hne ⟨τ,hτ⟩)⟩

end DirichletWeylBound.TernaryThetaRamifiedOddPairing
