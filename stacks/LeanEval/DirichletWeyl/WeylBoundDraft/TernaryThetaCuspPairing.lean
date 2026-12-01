module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaCuspPairing
open Matrix UpperHalfPlane TernaryThetaDiscriminant TernaryThetaCosetKernel
open TernaryThetaCosetRegularity TernaryThetaInvariant CuspCompactCore Set
open scoped MatrixGroups

/-- Antilinear in the Maass vector, with the actual theta phase and sqrt(Im τ) unchanged. -/
def pairing (N : ℕ) (F : ℍ→ℂ) (r : Residues N) (z τ : ℍ) : ℂ :=
  star (F z)*TernaryThetaCosetKernel.normalized N r z τ

lemma continuous_pairing (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F) (r : Residues N) :
    Continuous (fun p : ℍ×ℍ => pairing N F r p.1 p.2) := by
  unfold pairing TernaryThetaCosetKernel.normalized
  exact (hF.comp continuous_fst).star.mul
    (((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (UpperHalfPlane.continuous_im.comp continuous_snd)))).mul (continuous_raw N r))

lemma continuous_translated_pairing (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F)
    (r : Residues N) (σ : SL(2,ℤ)) :
    Continuous (fun p : ℍ×ℍ => pairing N F r (σ • p.1) p.2) := by
  apply (continuous_pairing N F hF r).comp (f:=fun p : ℍ×ℍ => (σ • p.1,p.2))
  simp_rw [←realMatrix_smul]
  exact ((continuous_const_smul (realMatrix σ)).comp continuous_fst).prodMk continuous_snd

lemma norm_pairing (N : ℕ) (F : ℍ→ℂ) (r : Residues N) (z τ : ℍ) :
    ‖pairing N F r z τ‖=‖F z‖*‖TernaryThetaCosetKernel.normalized N r z τ‖ := by
  simp [pairing]

lemma height_bounds {K : Set ℍ} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃δ : ℝ,0<δ ∧ ∃M : ℝ,∀τ∈K,δ≤τ.im ∧ τ.im≤M := by
  obtain ⟨u,hu,hmin⟩ := hK.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨M,hM⟩ := (hK.image UpperHalfPlane.continuous_im).bddAbove
  exact ⟨u.im,u.im_pos,M,fun τ hτ => ⟨hmin hτ,hM ⟨τ,hτ,rfl⟩⟩⟩

lemma polynomial_exp_bound {b : ℝ} (hb : 0<b) (k : ℕ) {y : ℝ} (hy : 0≤y) :
    y^k*Real.exp (-b*y)≤(k.factorial:ℝ)/b^k := by
  have hf : 0<(k.factorial:ℝ) := by positivity
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (b*y) (mul_nonneg hb.le hy) k)
  have hh := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-b*y)).le
  have he : Real.exp (b*y)*(k.factorial:ℝ)*Real.exp (-b*y)=(k.factorial:ℝ) := by
    rw [mul_right_comm,←Real.exp_add]
    simp
  rw [he,mul_pow] at hh
  apply (le_div_iff₀ (pow_pos hb k)).mpr
  nlinarith only [hh]

/-- Actual coset kernel paired with any continuous vector having proved cusp decay is uniformly
bounded over a modular tile and a compact set of τ. The actual Maass vector is specialized below. -/
lemma tile_bound (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F) (r : Residues N)
    (σ : SL(2,ℤ)) {A b Y : ℝ} (hA : 0≤A) (hb : 0<b)
    (hdecay : ∀z : ℍ,Y≤z.im → ‖F (σ • z)‖≤A*Real.exp (-b*z.im))
    {K : Set ℍ} (hK : IsCompact K) :
    ∃B : ℝ,0≤B ∧ ∀z∈ModularGroup.fd,∀τ∈K,‖pairing N F r (σ • z) τ‖≤B := by
  by_cases hne : K.Nonempty
  · obtain ⟨δ,hδ,M,hτ⟩ := height_bounds hK hne
    obtain ⟨C,hC,hθ⟩ := TernaryThetaCuspBound.normalized_bound N r σ hδ M
    let H := max 1 Y
    obtain ⟨D,hD⟩ := (((truncated_compact H).prod hK).image
      (continuous_translated_pairing N F hF r σ).norm).bddAbove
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

end DirichletWeylBound.TernaryThetaCuspPairing
