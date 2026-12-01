module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspidalEigenspace
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspEigenvaluePositive
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactOrthonormalFinite

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalExceptionalSpectrumFinite
open Complex CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian
open OriginalCuspidalEigenspace
variable {q : ℕ} [NeZero q]

/-- Every original cusp Hilbert eigenbasis has only finitely many indices below any fixed nonnegative bound. -/
theorem finite_below (χ : DirichletCharacter ℂ q) {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (lam : ι→ℝ)
    (he : ∀ i,∃ hd : (e i).val∈Domain (character χ) (norm_character χ),
      laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩=(lam i:ℂ) • (e i).val)
    {L : ℝ} (_hL : 0≤L) : Finite {i : ι // lam i≤L} := by
  have hpos (i : ι) : 0<lam i := by
    obtain ⟨hd,hei⟩ := he i
    apply OriginalCuspEigenvaluePositive.positive χ ⟨(e i).val,hd⟩ (lam i) hei (e i).property
    intro hz
    have hzero : e i=0 := Subtype.ext hz
    have hn := e.orthonormal.norm_eq_one i
    rw [hzero,norm_zero] at hn
    norm_num at hn
  obtain ⟨K,hK,himg⟩ := (compact χ).image_closedBall_subset_compact (L+1)
  apply CompactOrthonormalFinite.finite (fun i : {i : ι // lam i≤L} => e i.val)
    (e.orthonormal.comp (fun i : {i : ι // lam i≤L} => i.val) Subtype.val_injective) hK
  intro i
  have hp : 0<lam i.val+1 := by linarith [hpos i.val]
  have hr := (mem_iff_resolvent χ (lam i.val) (e i.val)).mp
    ((mem_iff χ (hpos i.val).le (e i.val)).mpr (he i.val))
  have hres : resolvent χ (e i.val)=(((lam i.val+1)⁻¹:ℝ):ℂ) • e i.val := by
    apply Subtype.ext
    exact hr
  apply himg
  refine ⟨((lam i.val+1:ℝ):ℂ) • e i.val,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,e.orthonormal.norm_eq_one,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    linarith [i.property]
  · change resolvent χ (((lam i.val+1:ℝ):ℂ) • e i.val)=e i.val
    rw [map_smul,hres,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hp.ne',Complex.ofReal_one,one_smul]

/-- The entire exceptional index set, including the threshold 1/4, is finite. -/
theorem exceptional (χ : DirichletCharacter ℂ q) {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (lam : ι→ℝ)
    (he : ∀ i,∃ hd : (e i).val∈Domain (character χ) (norm_character χ),
      laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩=(lam i:ℂ) • (e i).val) :
    Finite {i : ι // lam i≤1/4} :=
  finite_below χ e lam he (by norm_num)

end DirichletWeylBound.OriginalExceptionalSpectrumFinite
