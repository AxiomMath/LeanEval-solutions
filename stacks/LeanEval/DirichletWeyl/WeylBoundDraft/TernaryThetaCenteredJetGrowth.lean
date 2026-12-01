module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCenteredJetBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTileUniformPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaCenteredJetGrowth
open UpperHalfPlane Complex Set Matrix
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
open TernaryThetaSelectedDilation TernaryThetaRectangularVectorGap TernaryThetaMajorant
open scoped MatrixGroups
variable (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)

lemma compact_bound {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (j k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ p : ℝ × ℝ, δ ≤ p.2 →
      p.2^n*‖TernaryThetaCenteredJets.sum odd M R r z j k p‖ ≤ C := by
  obtain ⟨D,hD,τ,hb⟩ := TernaryThetaCenteredJetBounds.sum_bound odd M R r hδ j k n
  obtain ⟨a,ha,hgap⟩ := compact_majorant_gap M R (hK.image TernaryThetaHalfCuspCoercivity.continuous_halfSource)
  have hc : Continuous (fun z => TernaryThetaHalfComponentIntegrability.evenKernel M R r z τ) :=
    (TernaryThetaHalfComponentIntegrability.continuous_evenKernel M R r).comp
      (continuous_id.prodMk continuous_const)
  obtain ⟨B,hB⟩ := (hK.image hc.norm).bddAbove
  refine ⟨(D/a^n)*max B 0,by positivity,?_⟩
  intro z hz p hp
  exact (hb z a ha (hgap (halfSource z) ⟨z,hz,rfl⟩ r) p hp).trans
    (mul_le_mul_of_nonneg_left ((hB ⟨z,hz,rfl⟩).trans (le_max_left _ _)) (by positivity))

lemma cusp_bound (σ : SL(2,ℤ)) {δ : ℝ} (hδ : 0 < δ) (j k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, |z.re| ≤ 1/2 → 1 ≤ z.im → ∀ p : ℝ × ℝ, δ ≤ p.2 →
      p.2^n*‖TernaryThetaCenteredJets.sum odd M R r (σ • z) j k p‖ ≤ C*z.im^(2*n+6) := by
  obtain ⟨D,hD,τ,hb⟩ := TernaryThetaCenteredJetBounds.sum_bound odd M R r hδ j k n
  obtain ⟨c,hc,hco⟩ := TernaryThetaHalfCuspCoercivity.tile_lower σ
  obtain ⟨B,hB,hkernel⟩ := TernaryThetaHalfCuspBounds.even_normalized_bound M R r σ τ.im_pos τ.im
  let a := c*(gap M R)^2
  have ha : 0 < a := by dsimp [a];positivity [gap_pos M R]
  refine ⟨D*B/a^n,by positivity,?_⟩
  intro z hx hy p hp
  have hy2 : 0 < z.im^2 := sq_pos_of_pos z.im_pos
  have hgap (w : Fin 3 → ℤ) (hw : point M R r w ≠ 0) :
      a/z.im^2 ≤ majorant (halfSource (σ • z)) (point M R r w) := by
    apply (div_le_iff₀ hy2).mpr
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (gap_pos M R).le (point_gap M R r w hw) 2) hc.le
    exact h.trans (by simpa only [mul_comm] using hco z hx hy (point M R r w))
  have hh := hb (σ • z) (a/z.im^2) (div_pos ha hy2) hgap p hp
  have hB' : ‖TernaryThetaHalfComponentIntegrability.evenKernel M R r (σ • z) τ‖ ≤ B*z.im^6 :=
    hkernel z hx hy τ le_rfl le_rfl
  apply hh.trans
  calc
    _ ≤ (D/(a/z.im^2)^n)*(B*z.im^6) := mul_le_mul_of_nonneg_left hB' (by positivity)
    _ = (D*B/a^n)*z.im^(2*n+6) := by
      rw [div_pow,pow_add,←pow_mul]
      field_simp

lemma source_pair_bound (D : ℕ) [NeZero D] (F : ℍ → ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F) {δ : ℝ} (hδ : 0 < δ) (j k n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ TernaryThetaPrincipalDomain.domain D,
      ∀ p : ℝ × ℝ, δ ≤ p.2 → p.2^n*‖star (F z)*TernaryThetaCenteredJets.sum odd M R r z j k p‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := FiniteTileUniformPairing.domain_bound D F hF hd
    (fun p z => p.2^n*‖TernaryThetaCenteredJets.sum odd M R r z j k p‖) {p : ℝ × ℝ | δ ≤ p.2}
    (fun K hK => compact_bound odd M R r hK hδ j k n) (2*n+6)
    (fun σ => cusp_bound odd M R r σ hδ j k n)
  refine ⟨B,hB,?_⟩
  intro z hz p hp
  simpa only [norm_mul,norm_star,mul_left_comm] using hb z hz p hp

end DirichletWeylBound.TernaryThetaCenteredJetGrowth
