module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Data.Nat.Choose.Multinomial

set_option maxSynthPendingDepth 3

@[expose] public section
open Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.StripTailJetBounds
variable {E : Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

lemma lifted_bound {g : ℝ→E}(hg : ContDiff ℝ ∞ g){a b : ℝ}
    (hs : Function.support g⊆Icc a b)(N : ℕ) :
    ∃D : ℝ,1≤D ∧ ∀n≤N,∀p : ℝ×ℝ,‖iteratedFDeriv ℝ n (fun p : ℝ×ℝ=>g p.2) p‖≤D := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound hg (isCompact_Icc : IsCompact (Icc a b)) N
  have hglobal := CompactJetBounds.jet_bound_global isClosed_Icc hs (by linarith only [hD] : 0≤D) N hb
  refine ⟨D,hD,?_⟩
  intro n hn p
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  change ‖iteratedFDeriv ℝ n (g ∘ L) p‖≤D
  rw [L.iteratedFDeriv_comp_right hg p (by simp : (n:ℕ∞ω)≤∞)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    _ ≤ ‖iteratedFDeriv ℝ n g (L p)‖*∏_i : Fin n,(1:ℝ) := by
      gcongr
      exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
    _ ≤ D := by simpa using hglobal n hn (L p)

/-- Smooth strip-supported functions constant in the horizontal variable at both ends have
uniformly bounded derivatives of every fixed finite order. -/
theorem exists_bound {F : ℝ×ℝ→E}{g : ℝ→E}(hF : ContDiff ℝ ∞ F)(hg : ContDiff ℝ ∞ g)
    {a b t₀ t₁ : ℝ}(hFs : Function.support F⊆univ ×ˢ Icc a b)(hgs : Function.support g⊆Icc a b)
    (hsmall : ∀t≤t₀,(fun w=>F (t,w))=0)(hlarge : ∀t,t₁≤t → (fun w=>F (t,w))=g)(N : ℕ) :
    ∃C : ℝ,1≤C ∧ ∀n≤N,∀p : ℝ×ℝ,‖iteratedFDeriv ℝ n F p‖≤C := by
  obtain ⟨C,hC,hb⟩ := CompactJetBounds.exists_jet_bound hF
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc t₀ t₁ ×ˢ Icc a b)) N
  obtain ⟨D,hD,hd⟩ := lifted_bound hg hgs N
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  apply CompactJetBounds.jet_bound_global (isClosed_univ.prod isClosed_Icc) hFs
    (by positivity : 0≤max C D) N
  intro n hn p hp
  by_cases ht0 : p.1<t₀
  · have he : F=ᶠ[𝓝 p] (fun _=>0) := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds ht0] with x hx
      exact congrFun (hsmall x.1 hx.le) x.2
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    positivity
  · by_cases ht1 : t₁<p.1
    · have he : F=ᶠ[𝓝 p] (fun x=>g x.2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht1] with x hx
        exact congrFun (hlarge x.1 hx.le) x.2
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
      exact (hd n hn p).trans (le_max_right _ _)
    · exact (hb n hn p ⟨⟨le_of_not_gt ht0,le_of_not_gt ht1⟩,hp.2⟩).trans (le_max_left _ _)

end DirichletWeylBound.StripTailJetBounds
