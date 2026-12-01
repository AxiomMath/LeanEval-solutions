module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorGap
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorDecay
open UpperHalfPlane Set TernaryThetaOddDiscriminant TernaryThetaOddVectorKernel
open TernaryThetaOddSchwartz TernaryThetaMajorant TernaryThetaOddVectorBounds
open TernaryThetaOddVectorGap

/-- A genuine upper-half-plane base point at a prescribed positive height. -/
def heightPoint (v : ℝ) (hv : 0<v) : ℍ := ⟨v*Complex.I,by simpa using hv⟩

@[simp] lemma heightPoint_im (v : ℝ) (hv : 0<v) : (heightPoint v hv).im=v := by
  simp [heightPoint]

lemma test_zero (z τ : ℍ) : test z τ 0=0 := by
  rw [test_apply]
  simp [negative_formula]

/-- The zero vector disappears in the actual odd Schwartz kernel; all other vectors have a gap. -/
lemma term_decay (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ)
    {δ a : ℝ} (hδ : 0<δ) (_ha : 0<a) (hτ : δ≤τ.im)
    (hgap : ∀w : Fin 3→ℤ,point N r w≠0 → a≤majorant z (point N r w))
    (w : Fin 3→ℤ) :
    ‖term N r z τ w‖≤Real.exp (-Real.pi*a*τ.im)*
      ‖term N r z (heightPoint (δ/2) (by positivity)) w‖ := by
  by_cases hw : point N r w=0
  · simp [term,hw,test_zero]
  have hM := hgap w hw
  have hM0 := nonneg z (point N r w)
  have h1 : τ.im*a≤(2*τ.im-δ)*majorant z (point N r w) := by
    have h2 := mul_le_mul_of_nonneg_left hM τ.im_pos.le
    have h3 := mul_nonneg (sub_nonneg.mpr hτ) hM0
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  simp only [norm_term,heightPoint_im]
  rw [mul_left_comm (Real.exp (-Real.pi*a*τ.im))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith

lemma raw_decay (N : ℕ) [NeZero N] (r : Residues N) (z : ℍ)
    {δ : ℝ} (hδ : 0<δ) :
    ∃a C : ℝ,0<a ∧ 0≤C ∧ ∀τ : ℍ,δ≤τ.im → ‖raw N r z τ‖≤C*Real.exp (-a*τ.im) := by
  obtain ⟨b,hb,hgap⟩ := compact_majorant_gap N (isCompact_singleton (x:=z))
  let τ₀ := heightPoint (δ/2) (show 0<δ/2 by positivity)
  let C := ∑'w : Fin 3→ℤ,‖term N r z τ₀ w‖
  have hs := (TernaryThetaOddVectorKernel.summable N r z τ₀).norm
  refine ⟨Real.pi*b,C,mul_pos Real.pi_pos hb,tsum_nonneg (fun _=>norm_nonneg _),?_⟩
  intro τ hτ
  have h := ((TernaryThetaOddVectorKernel.summable N r z τ).norm.tsum_le_tsum
    (fun w=>term_decay N r z τ hδ hb hτ (hgap z (mem_singleton z) r) w)
    (hs.mul_left (Real.exp (-Real.pi*b*τ.im))))
  have hh := (norm_tsum_le_tsum_norm (TernaryThetaOddVectorKernel.summable N r z τ).norm).trans h
  rw [tsum_mul_left] at hh
  simpa only [raw,C,τ₀,neg_mul,mul_neg,mul_comm,mul_left_comm,mul_assoc] using hh

lemma normalized_decay (N : ℕ) [NeZero N] (r : Residues N) (z : ℍ)
    {δ : ℝ} (hδ : 0<δ) :
    ∃a C : ℝ,0<a ∧ 0≤C ∧ ∀τ : ℍ,δ≤τ.im →
      ‖normalized N r z τ‖≤C*τ.im^(3/2:ℝ)*Real.exp (-a*τ.im) := by
  obtain ⟨a,C,ha,hC,h⟩ := raw_decay N r z hδ
  refine ⟨a,C,ha,hC,?_⟩
  intro τ hτ
  rw [normalized,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg τ.im_pos.le _)]
  have hh := mul_le_mul_of_nonneg_left (h τ hτ) (Real.rpow_nonneg τ.im_pos.le (3/2))
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

end DirichletWeylBound.TernaryThetaOddVectorDecay
