module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspMeromorphicPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowContinuationRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspScatteringRegularity
open Complex AllCuspLogPackets AllCuspFiniteCells AllCuspFiniteRowKernel
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma analyticAt_Gamma_region {s : ℂ} (hs : 0 < s.re ∨ s.im ≠ 0) : AnalyticAt ℂ Gamma s := by
  rcases hs with hs | hs
  · apply DifferentiableOn.analyticAt (s:={z : ℂ|0 < z.re})
    · intro z hz
      apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
      intro m he
      have hr := congrArg Complex.re he
      simp only [neg_re,natCast_re] at hr
      have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
      dsimp at hz
      linarith
    · exact (isOpen_lt continuous_const continuous_re).mem_nhds hs
  · apply DifferentiableOn.analyticAt (s:={z : ℂ|z.im ≠ 0})
    · intro z hz
      apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
      intro m he
      exact hz (by simpa using congrArg Complex.im he)
    · exact (isOpen_ne.preimage continuous_im).mem_nhds hs

/-- On the closed critical half-plane the only possible singular points are 1/2 and 1.
This uses genuine Dirichlet L-function nonvanishing on its closed one-half-plane. -/
lemma analyticAt_continued (i j : SingularCusp χ) {s : ℂ}
    (hs : 1/2 ≤ s.re) (hsHalf : s ≠ 1/2) (hsOne : s ≠ 1) :
    AnalyticAt ℂ (AllCuspScatteringContinuation.continued χ i j) s := by
  unfold AllCuspScatteringContinuation.continued
  have hgamma : 0 < (s-1/2).re ∨ (s-1/2).im ≠ 0 := by
    by_cases h : 1/2 < s.re
    · left; simp; linarith
    · right
      have hr : s.re=1/2 := by linarith
      intro hi
      apply hsHalf
      apply Complex.ext
      · simpa using hr
      · simpa using hi
  have hg : AnalyticAt ℂ (fun z : ℂ=>Gamma (z-1/2)) s :=
    (analyticAt_Gamma_region hgamma).comp (f:=fun z : ℂ=>z-1/2) (analyticAt_id.sub analyticAt_const)
  have hp : AnalyticAt ℂ (fun z : ℂ=>(scale χ i j:ℂ)^(-(2*z))) s := by
    have hc : (scale χ i j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos χ i j).ne'
    exact (((differentiable_id.const_mul (2:ℂ)).neg).const_cpow (c:=(scale χ i j:ℂ))
      (Or.inl hc)).analyticAt s
  have hw : 1 ≤ (2*s).re := by simp; linarith
  have hw1 : 2*s ≠ 1 := by
    intro he
    apply hsHalf
    calc s=(2*s)/2 := by ring
         _=1/2 := by rw [he]
  have hw2 : 2*s ≠ 2 := by
    intro he
    apply hsOne
    calc s=(2*s)/2 := by ring
         _=1 := by rw [he]; norm_num
  have hr := (FiniteRowContinuationRegularity.analyticAt_continued ⟨q,NeZero.pos q⟩
    (rowKernel (q:=q) χ i j) hw hw1 hw2).comp (f:=fun z : ℂ=>2*z)
      (analyticAt_const.mul analyticAt_id)
  exact ((analyticAt_const.mul hg).div (analyticAt_Gamma_region (.inl (by linarith)))
    (Gamma_ne_zero_of_re_pos (by linarith))).mul (hp.mul (analyticAt_const.mul hr))

lemma analyticAt_kernel (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) {s : ℂ}
    (hs : 1/2 ≤ s.re) (hsHalf : s ≠ 1/2) (hsOne : s ≠ 1) :
    AnalyticAt ℂ (AllCuspMeromorphicPacket.kernel χ i j g h) s := by
  exact ((CompactReflectedLaplace.differentiable_pair g.property.1.continuous g.property.2
    h.property.1.continuous h.property.2).analyticAt s).mul (analyticAt_continued χ j i hs hsHalf hsOne)

end DirichletWeylBound.AllCuspScatteringRegularity
