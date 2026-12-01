module
import LeanEval.DirichletWeyl.WeylBoundDraft.CompactInjectiveEigenbasis
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Positive

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactPositiveEigenbasis
open Module.End
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H)

/-- The compact spectral theorem yields a complete basis with positive real contraction values. -/
theorem exists_basis (hcomp : IsCompactOperator T) (hinj : Function.Injective T)
    (hpos : T.IsPositive) (hnorm : ‖T‖ ≤ 1) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H) (μ : ι → ℝ),
      ∀ i, 0 < μ i ∧ μ i ≤ 1 ∧ T (b i) = (μ i : ℂ) • b i := by
  obtain ⟨ι,b,z,hz⟩ := CompactInjectiveEigenbasis.exists_basis T hcomp hinj hpos.isSymmetric
  have hb (i : ι) : b i ≠ 0 := b.orthonormal.ne_zero i
  have hreal (i : ι) : (z i).re = z i := by
    have he : HasEigenvalue T.toLinearMap (z i) :=
      hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (hz i), hb i⟩
    have hc := hpos.isSymmetric.conj_eigenvalue_eq_self he
    have hi := congrArg Complex.im hc
    apply Complex.ext
    · rfl
    · simp only [Complex.conj_im] at hi
      simp only [Complex.ofReal_im]
      linarith
  have hnz (i : ι) : z i ≠ 0 := by
    intro h
    have he : T (b i) = T 0 := by rw [hz i, h, zero_smul, map_zero]
    exact hb i (hinj he)
  have hnonneg (i : ι) : 0 ≤ (z i).re := by
    apply eigenvalue_nonneg_of_nonneg
      (show HasEigenvalue T.toLinearMap ((z i).re : ℂ) from by
        rw [hreal]
        exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (hz i), hb i⟩)
    exact hpos.re_inner_nonneg_right
  refine ⟨ι,b,fun i => (z i).re, ?_⟩
  intro i
  have hp : 0 < (z i).re := lt_of_le_of_ne (hnonneg i) (by
    intro h
    apply hnz i
    rw [← hreal i, ← h]
    exact Complex.ofReal_zero)
  have hn : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hbound := T.le_opNorm (b i)
  rw [hz i, norm_smul, hn, mul_one, mul_one] at hbound
  have hnzre : ‖z i‖ = (z i).re := by
    conv_lhs => rw [← hreal i]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  refine ⟨hp, ?_, ?_⟩
  · exact (hnzre ▸ hbound).trans hnorm
  · rw [hreal]
    exact hz i

end DirichletWeylBound.CompactPositiveEigenbasis
