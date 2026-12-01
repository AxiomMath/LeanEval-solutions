module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowTestGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactSpectralIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowTestHilbert
open Real Complex MeasureTheory Set OriginalKLLowTest
open scoped ComplexConjugate

lemma continuous_seed (T : ℝ) (hT : 0<T) : ContinuousOn (seed T) (Ioi 0) := by
  rw [seed_eq T hT]
  exact LogSchwartzSeed.continuousOn (profile T hT).continuous

/-- The true original low-test finite automorphic vector, with the Fricke character twist. -/
def vector (T : ℝ) (hT : 0<T) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i) :
    CompactQuotientL2.DomainL2 q :=
  OriginalNoncompactFiniteVector.value χ s (fun i => a i*conj (χ (n i:ZMod q))) n hn
    (seed T) (continuous_seed T hT)

variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i)
    (N : ℕ) (hN : 0<N) (hnN : ∀i,n i≤N)

/-- The actual low-test vector has exactly the full twisted Gram norm. -/
theorem norm_sq : ‖vector T hT χ s a n hn‖^2=
    OriginalNoncompactFiniteVector.geometry χ s (fun i => a i*conj (χ (n i:ZMod q))) n (seed T) := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  have he := (isometry T hT).1
  rw [seed_eq T hT] at he
  have H := OriginalNoncompactFiniteVector.norm_sq_eq (profile T hT) (profile T hT).continuous
    (LowTestSeedExponential.integrable_moment T hT) hC hb he χ s
    (fun i => a i*conj (χ (n i:ZMod q))) n hn
  simpa only [←seed_eq T hT,vector] using H

include hχ hN hnN in
/-- Exact selected continuous projection norm for the actual low-test automorphic vector. -/
theorem projected_norm_sq :
    ‖OriginalFrickeChannel.projection χ hχ (vector T hT χ s a n hn)‖^2=
      (2*Real.pi)⁻¹*(∫t:ℝ,OriginalLowTestGeometry.density T χ s a n t) := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  have he := (isometry T hT).1
  rw [seed_eq T hT] at he
  have hi (t:ℝ) := OriginalKLLowGeometry.integrable_transform T hT t
  simp only [seed_eq T hT] at hi
  have H := OriginalNoncompactSpectralIdentity.projected_norm_sq (profile T hT) (profile T hT).continuous
    (LowTestSeedExponential.integrable_moment T hT) hC hb he χ hχ s a n hn N hN hnN hi
  simpa only [←seed_eq T hT,vector,OriginalFrickeCommonBessel.weight,normalization T hT,
    OriginalLowTestGeometry.density] using H

include hχ hN hnN in
/-- The exact low-test full geometry decomposes into genuine cusp, selected continuous and
remaining orthogonal squared norms. No completeness of the selected channel is assumed. -/
theorem norm_sq_identity {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) :
    OriginalNoncompactFiniteVector.geometry χ s (fun i => a i*conj (χ (n i:ZMod q))) n (seed T)=
      (∑'j,‖OriginalPoincareParseval.coefficient χ e (vector T hT χ s a n hn) j‖^2)+
      (2*Real.pi)⁻¹*(∫t:ℝ,OriginalLowTestGeometry.density T χ s a n t)+
      ‖OriginalFrickeChannelParseval.residual χ hχ (vector T hT χ s a n hn)‖^2 := by
  rw [←norm_sq T hT χ s a n hn,OriginalFrickeChannelParseval.norm_sq_identity χ hχ e,
    ←OriginalFrickeChannel.integral_norm_sq,projected_norm_sq T hT χ hχ s a n hn N hN hnN]

include hχ hN hnN in
/-- The true cusp and selected continuous low-test spectrum are bounded by exact full geometry. -/
theorem joint_bessel {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) :
    (∑'j,‖OriginalPoincareParseval.coefficient χ e (vector T hT χ s a n hn) j‖^2)+
      (2*Real.pi)⁻¹*(∫t:ℝ,OriginalLowTestGeometry.density T χ s a n t)≤
    OriginalNoncompactFiniteVector.geometry χ s (fun i => a i*conj (χ (n i:ZMod q))) n (seed T) := by
  rw [norm_sq_identity T hT χ hχ s a n hn N hN hnN e]
  exact le_add_of_nonneg_right (sq_nonneg _)

end DirichletWeylBound.OriginalLowTestHilbert
