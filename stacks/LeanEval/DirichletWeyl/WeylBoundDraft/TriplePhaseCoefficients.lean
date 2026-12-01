module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPoissonDomination
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace DirichletWeylBound.TriplePhaseCoefficients
open CoupledPoissonDomination

/-- A fixed smooth positive extension of the square-root coordinate. -/
def root (u : ℝ) : ℝ := Real.sqrt (positiveClip (1/4) u)

lemma root_pos (u : ℝ) : 0 < root u := by
  apply Real.sqrt_pos.mpr
  exact (by norm_num : (0 : ℝ)<(1/4)/2).trans_le (positiveClip_lower (by norm_num) u)

lemma contDiff_root : ContDiff ℝ ∞ root :=
  (contDiff_positiveClip (1/4)).sqrt (fun u => ((by norm_num : (0 : ℝ)<(1/4)/2).trans_le
    (positiveClip_lower (by norm_num) u)).ne')

lemma root_eq {u : ℝ} (hu : (1/4 : ℝ) ≤ u) : root u=Real.sqrt u := by
  unfold root
  rw [positiveClip_eq (by norm_num) hu]

lemma hasDerivAt_root {u : ℝ} (hu : (1/4 : ℝ) < u) :
    HasDerivAt root (1/(2*Real.sqrt u)) u := by
  have he : root =ᶠ[nhds u] Real.sqrt := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact root_eq hv.le
  exact (Real.hasDerivAt_sqrt (by linarith : u≠0)).congr_of_eventuallyEq he

/-- Compactified reciprocal slope; its denominator is globally clipped away from zero. -/
def coefficient (p : ℝ × ℝ × ℝ) : ℂ :=
  (p.1 / positiveClip (1/8) (p.1*p.2.1/root p.2.2+1-p.1) : ℝ)

lemma contDiff_coefficient : ContDiff ℝ ∞ coefficient := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => root p.2.2) :=
    contDiff_root.comp (contDiff_snd.snd)
  have hd : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      positiveClip (1/8) (p.1*p.2.1/root p.2.2+1-p.1)) :=
    (contDiff_positiveClip _).comp
      (((contDiff_fst.mul contDiff_snd.fst).div hr (fun p => (root_pos p.2.2).ne')).add contDiff_const |>.sub contDiff_fst)
  apply Complex.ofRealCLM.contDiff.comp
  exact contDiff_fst.div hd (fun p => ((by norm_num : (0 : ℝ)<(1/8)/2).trans_le
    (positiveClip_lower (by norm_num) _)).ne')

lemma contDiff_slice (b A : ℝ) : ContDiff ℝ ∞ (fun u => coefficient (b,A,u)) :=
  contDiff_coefficient.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

lemma root_bounds {u : ℝ} (hu : u ∈ Icc (1/2 : ℝ) 2) :
    0 < root u ∧ root u ≤ 2 := by
  refine ⟨root_pos u,?_⟩
  rw [root_eq (by linarith [hu.1])]
  have hsq := Real.sq_sqrt (by linarith [hu.1] : 0≤u)
  have hp := Real.sqrt_nonneg u
  nlinarith [hu.2]

lemma coefficient_eq {b A u : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hA : A ∈ Icc (1/2 : ℝ) 2) (hu : u ∈ Icc (1/2 : ℝ) 2) :
    coefficient (b,A,u) = (b/(b*A/Real.sqrt u+1-b) : ℝ) := by
  have hr := root_bounds hu
  have ha : (1/4 : ℝ) ≤ A/root u := (le_div_iff₀ hr.1).mpr (by nlinarith [hA.1])
  have hd : (1/8 : ℝ) ≤ b*A/root u+1-b := by
    have hh := mul_le_mul_of_nonneg_left ha hb.1
    have he : b*(A/root u)=b*A/root u := by ring
    rw [he] at hh
    nlinarith [hb.2]
  unfold coefficient
  rw [positiveClip_eq (by norm_num) hd,root_eq (by linarith [hu.1])]

/-- Taking a scalar slice does not enlarge the full derivative norm. -/
lemma norm_slice_deriv_le (F : ℝ × ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (b A u : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (fun v => F (b,A,v)) u‖ ≤ ‖iteratedFDeriv ℝ n F (b,A,u)‖ := by
  let L : ℝ →L[ℝ] (ℝ × ℝ × ℝ) :=
    (0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
  let G : (ℝ × ℝ × ℝ) → ℂ := fun p => F ((b,A,0)+p)
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_const.add contDiff_id)
  have he : (fun v => F (b,A,v))=G ∘ L := by funext v; simp [G,L]
  rw [he,iteratedDeriv,L.iteratedFDeriv_comp_right hG u (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hg : iteratedFDeriv ℝ n G (L u)=iteratedFDeriv ℝ n F (b,A,u) := by
    dsimp [G]
    rw [iteratedFDeriv_comp_add_left]
    simp [L]
  rw [hg]
  exact ((iteratedFDeriv ℝ n F (b,A,u)).le_opNorm _).trans_eq (by simp [L,Prod.norm_def])

/-- All constants precede the compactified frequency and spatial parameters. -/
theorem exists_derivative_bound (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ b A u : ℝ, b ∈ Icc (0 : ℝ) 1 → A ∈ Icc (1/2 : ℝ) 2 → u ∈ Icc (1/2 : ℝ) 2 →
      ∀ j ≤ n, ‖iteratedDeriv j (fun v => coefficient (b,A,v)) u‖ ≤ D := by
  let K : Set (ℝ × ℝ × ℝ) := Icc (0,1/2,1/2) (1,2,2)
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => ∑ j ∈ Finset.range (n+1),
      ‖iteratedFDeriv ℝ j coefficient p‖) := by
    apply continuous_finsetSum
    intro j _
    exact (contDiff_coefficient.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact K).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro b A u hb hA hu j hj
  have hp : (b,A,u) ∈ K := ⟨⟨hb.1,hA.1,hu.1⟩,⟨hb.2,hA.2,hu.2⟩⟩
  apply (norm_slice_deriv_le coefficient contDiff_coefficient b A u j).trans
  have hsum : ‖iteratedFDeriv ℝ j coefficient (b,A,u)‖ ≤
      ∑ k ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ k coefficient (b,A,u)‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (iteratedFDeriv ℝ k coefficient (b,A,u))) (show j ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
  exact hsum.trans ((le_abs_self _).trans ((hD _ hp).trans (le_max_right _ _)))

end DirichletWeylBound.TriplePhaseCoefficients
