module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNoncompactPoincare

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalProfileNormBound
open Real Complex MeasureTheory Set UniversalKernelCubicBound
open OriginalNoncompactPoincare OriginalGramModulusLimit

/-- The convergent scalar modulus majorant in the genuine full Gram identity. -/
def modulusSum (q : ℕ) : ℝ := ∑'r : ℕ+,1/((q*r.val:ℕ):ℝ)^2
lemma modulusSum_nonneg (q : ℕ) : 0≤modulusSum q := tsum_nonneg fun _ => by positivity

/-- A quantitative bound on the norm of the actual Hilbert limit, from its full original Gram. -/
theorem norm_sq_le (F : ℝ→ℂ) (hF : Continuous F)
    (hFm : Integrable (momentDensity F)) {C M E : ℝ} (hC : 0≤C)
    (hFb : ∀r,‖F r‖≤C*Real.exp r)
    (hM : (∫r,momentDensity F r)≤M)
    (he : IntegrableOn (fun y : ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
    (hE : HyperbolicSeedDiagonal.mass (LogSchwartzSeed.seed F)≤E)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 0<n) :
    ‖vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn hF)‖^2≤
      E+(C*M*(∫u : ℝ,horizontal u))*((n:ℝ)*n)*modulusSum q := by
  have hs := OriginalGramModulusLimit.summable_norm F F hFm hC hFb n n hn hn χ
  have hb := OriginalGramCubicBound.norm_term_le F F hFm hC hFb n n hn hn χ
  have ht := hs.tsum_le_tsum hb (summable_majorant (q:=q) (constant F C*((n:ℝ)*n)))
  have heq : (∑'r : ℕ+,constant F C*((n:ℝ)*n)/((q*r.val:ℕ):ℝ)^2)=
      constant F C*((n:ℝ)*n)*modulusSum q := by
    simp only [modulusSum,div_eq_mul_inv,one_mul,tsum_mul_left]
  rw [heq] at ht
  have hc : constant F C≤C*M*(∫u : ℝ,horizontal u) := by
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hC)
    exact integral_nonneg horizontal_nonneg
  rw [OriginalNoncompactPoincare.norm_sq_eq F hF hFm hC hFb he χ n hn,
    OriginalMixedGramLimit.gramLimit,ite_eq_left rfl,Complex.add_re,Complex.ofReal_re]
  apply add_le_add hE
  apply (Complex.re_le_norm _).trans
  apply (norm_tsum_le_tsum_norm hs).trans
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (modulusSum_nonneg q))

end DirichletWeylBound.OriginalProfileNormBound
