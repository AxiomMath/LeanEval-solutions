module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineEvenMassEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.ParitySelectedPointGap
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineEvenTargetDecay
open Matrix UpperHalfPlane Set
open TernaryThetaAffineEvenFinite TernaryThetaAffineEvenIndexed AffineEvenMassEnvelope TernaryThetaMajorant
open TernaryThetaOddVectorDecay (heightPoint heightPoint_im)
open TernaryThetaGaussianScale
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

lemma term_decay (χ : DirichletCharacter ℂ q) (z τ : ℍ)
    {δ a : ℝ} (hδ : 0<δ) (hτ : δ≤τ.im)
    (hgap : ∀w : Fin 3→ℤ,TernaryThetaCosetKernel.point (q*q) 0 w≠0 →
      a≤majorant z (TernaryThetaCosetKernel.point (q*q) 0 w)) (w : Fin 3→ℤ) :
    ‖indexedTerm χ z τ w‖≤Real.exp (-Real.pi*a*τ.im)*
      ‖indexedTerm χ z (heightPoint (δ/2) (by positivity)) w‖ := by
  by_cases hw : w=0
  · subst w
    rw [indexed_zero,indexed_zero]
    simp
  have hp : TernaryThetaCosetKernel.point (q*q) 0 w≠0 := (AffineThetaZeroVector.point_eq_zero_iff (q*q) w).not.mpr hw
  have hM := hgap w hp
  have hM0 := nonneg z (TernaryThetaCosetKernel.point (q*q) 0 w)
  have h1 : τ.im*a≤(2*τ.im-δ)*majorant z (TernaryThetaCosetKernel.point (q*q) 0 w) := by
    have h2 := mul_le_mul_of_nonneg_left hM τ.im_pos.le
    have h3 := mul_nonneg (sub_nonneg.mpr hτ) hM0
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  simp only [TernaryThetaAffineEvenIndexed.indexed_formula,
    norm_mul,TernaryThetaCosetKernel.norm_term,heightPoint_im]
  rw [mul_left_comm (Real.exp (-Real.pi*a*τ.im))]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith

lemma compact_raw_decay (χ : DirichletCharacter ℂ q) {K : Set ℍ} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0<δ) :
    ∃a C : ℝ,0<a ∧ 0≤C ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im →
      ‖raw χ z τ‖≤C*Real.exp (-a*τ.im) := by
  obtain ⟨b,hb,hgap⟩ := ParitySelectedPointGap.compact_majorant_gap (q*q) hK
  obtain ⟨B,hB,hbound⟩ := AffineEvenMassEnvelope.uniform_bound χ hK (show 0<δ/2 by positivity)
  let C := ∑'w : Fin 3→ℤ,‖B w‖
  refine ⟨Real.pi*b,C,mul_pos Real.pi_pos hb,tsum_nonneg (fun _=>norm_nonneg _),?_⟩
  intro z hz τ hτ
  have ht (w : Fin 3→ℤ) : ‖indexedTerm χ z τ w‖≤Real.exp (-Real.pi*b*τ.im)*‖B w‖ := by
    apply (term_decay χ z τ hδ hτ (hgap z hz) w).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (hbound z hz (heightPoint (δ/2) (by positivity)) (by simp) w).trans (le_abs_self _)
  have hs := (summable_indexed χ z τ).norm
  have h := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ht
    (hB.norm.mul_left (Real.exp (-Real.pi*b*τ.im))))
  rw [tsum_mul_left] at h
  simpa only [←raw_eq,C,neg_mul,mul_neg,mul_comm,mul_left_comm,mul_assoc] using h

/-- Actual affine even target decay, with deterioration controlled on each ORIGINAL source cusp. -/
lemma cusp_raw_decay (χ : DirichletCharacter ℂ q) (σ : SL(2,ℤ)) {δ : ℝ} (hδ : 0<δ) :
    ∃a C : ℝ,0<a ∧ 0≤C ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀τ : ℍ,δ≤τ.im →
      ‖raw χ (σ • z) τ‖≤C*z.im^6*Real.exp (-a*τ.im/z.im^2) := by
  obtain ⟨c,hc,hco⟩ := TernaryThetaCuspCoercivity.tile_lower σ
  obtain ⟨C,hC,hbound⟩ := cusp_summand_bound χ σ (show 0<δ/2 by positivity)
  let a := Real.pi*c
  have ha : 0<a := mul_pos Real.pi_pos hc
  let W := ∑'w : Fin 3→ℤ,tripleWeight w
  refine ⟨a,C*W,ha,mul_nonneg hC (tsum_nonneg tripleWeight_nonneg),?_⟩
  intro z hx hy τ hτ
  let b := c/z.im^2
  have hgap (w : Fin 3→ℤ) (hw : TernaryThetaCosetKernel.point (q*q) 0 w≠0) :
      b≤majorant (σ • z) (TernaryThetaCosetKernel.point (q*q) 0 w) := by
    have h1 := hco z hx hy (TernaryThetaCosetKernel.point (q*q) 0 w)
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (ParitySelectedPointGap.point_gap (q*q) w hw) 2) hc.le
    apply (div_le_iff₀ (sq_pos_of_pos z.im_pos)).mpr
    nlinarith
  have ht (w : Fin 3→ℤ) : ‖indexedTerm χ (σ • z) τ w‖≤
      (Real.exp (-Real.pi*b*τ.im)*(C*z.im^6))*tripleWeight w := by
    apply (term_decay χ (σ • z) τ hδ hτ hgap w).trans
    have h := mul_le_mul_of_nonneg_left
      (hbound z hx hy (heightPoint (δ/2) (by positivity)) (by simp) w)
      (Real.exp_pos (-Real.pi*b*τ.im)).le
    simpa only [mul_assoc] using h
  have hs := (summable_indexed χ (σ • z) τ).norm
  have h := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ht
    (summable_tripleWeight.mul_left (Real.exp (-Real.pi*b*τ.im)*(C*z.im^6))))
  rw [tsum_mul_left] at h
  have he : -Real.pi*b*τ.im= -a*τ.im/z.im^2 := by dsimp [a,b];ring
  rw [he] at h
  simpa only [←raw_eq,W,mul_assoc,mul_comm,mul_left_comm] using h

end DirichletWeylBound.AffineEvenTargetDecay
