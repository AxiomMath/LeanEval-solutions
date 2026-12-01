module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellLogCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellTransverseChart

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.SinhShellTransverseCutoff
open SinhShellTransverseChart

def projection : Domain→L[ℝ](ℝ×ℝ) :=
  ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 4=>ℝ) 3).comp (ContinuousLinearMap.fst ℝ (ProductMellin.Space 4) ℝ)).prod
    (ContinuousLinearMap.snd ℝ (ProductMellin.Space 4) ℝ)

lemma projection_apply (p : Domain) : projection p=(p.1 3,p.2) := rfl

lemma norm_projection : ‖projection‖≤1 := by
  apply projection.opNorm_le_bound zero_le_one
  intro p
  change ‖(p.1 3,p.2)‖≤1*‖p‖
  rw [one_mul,Prod.norm_def]
  exact max_le ((PiLp.norm_apply_le p.1 3).trans (norm_fst_le p)) (norm_snd_le p)

/-- The original nearzero scale varies with the actual logarithmic modulus coordinate. -/
def cutoff (t : ℝ)(p : Domain) : ℂ := SinhShellLogCutoff.joint (projection p+(t,0))

lemma smooth (t : ℝ) : ContDiff ℝ ∞ (cutoff t) :=
  SinhShellLogCutoff.smooth.comp (projection.contDiff.add contDiff_const)

lemma support (t : ℝ) : Function.support (cutoff t)⊆univ ×ˢ Icc (1/2:ℝ) 2 := by
  intro p hp
  refine ⟨mem_univ _,?_⟩
  simpa only [projection_apply,Prod.mk_add_mk,add_zero] using (SinhShellLogCutoff.support hp).2

lemma original (u : ℝ){R : ℝ}(hR : 0<R)(p : Domain) :
    cutoff (u-Real.log R) p=SinhShellCutoff.cutoff (R/Real.exp (u+p.1 3)) p.2 := by
  simp only [cutoff,projection_apply,Prod.mk_add_mk,add_zero,SinhShellLogCutoff.joint,
    SinhShellCutoffJets.joint,SinhShellCutoff.cutoff]
  change SinhShellCutoff.window p.2*(1-ShortSmallCutoff.cutoff (Real.exp (p.1 3+(u-Real.log R))*p.2))=
    SinhShellCutoff.window p.2*(1-ShortSmallCutoff.cutoff (p.2/(R/Real.exp (u+p.1 3))))
  congr 2
  congr 1
  rw [show p.1 3+(u-Real.log R)=(u+p.1 3)-Real.log R by ring,Real.exp_sub,Real.exp_log hR]
  field_simp

/-- All true joint H/shell cutoff jets are independent of the free original scale ratio. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,1≤C ∧ ∀t : ℝ,∀n≤N,∀p : Domain,
    ‖iteratedFDeriv ℝ n (cutoff t) p‖≤C := by
  obtain ⟨C,hC,hb⟩ := SinhShellLogCutoff.exists_bound N
  refine ⟨C,hC,?_⟩
  intro t n hn p
  let F : ℝ×ℝ→ℂ := fun x=>SinhShellLogCutoff.joint (x+(t,0))
  have hf : ContDiff ℝ ∞ F := SinhShellLogCutoff.smooth.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ n (F ∘ projection) p‖≤C
  rw [projection.iteratedFDeriv_comp_right hf p (by simp : (n:ℕ∞ω)≤∞)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    _ ≤ ‖iteratedFDeriv ℝ n F (projection p)‖*∏_i : Fin n,(1:ℝ) := by
      gcongr
      exact norm_projection
    _ = ‖iteratedFDeriv ℝ n SinhShellLogCutoff.joint (projection p+(t,0))‖ := by
      simp only [Finset.prod_const,one_pow,mul_one]
      rw [iteratedFDeriv_comp_add_right]
    _ ≤ _ := hb n hn _

end DirichletWeylBound.SinhShellTransverseCutoff
