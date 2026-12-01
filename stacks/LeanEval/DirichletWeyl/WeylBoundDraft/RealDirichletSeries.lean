module
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Calculus.Deriv.Star

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
local notation "conj" => starRingEnd ℂ
namespace DirichletWeylBound.RealDirichletSeries
open Complex Filter Set
open scoped Topology

lemma conjugate_series (A : ℕ→ℂ) (hA : ∀n : ℕ,0<n →conj (A n)=A n) (s : ℂ) :
    LSeries A s=conj (LSeries A (conj s)) := by
  rw [LSeries,LSeries,conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · simp [LSeries.term,hn]
  · simp only [LSeries.term_of_ne_zero hn,map_div₀,hA n (Nat.pos_of_ne_zero hn)]
    congr 1
    simpa using Complex.conj_cpow (n:ℂ) s (by simp [Real.pi_ne_zero.symm])

/-- Actual entire continuation of a real Dirichlet series satisfies Schwarz reflection. -/
lemma reflection {L : ℂ→ℂ} (hL : Differentiable ℂ L) (A : ℕ→ℂ)
    (hA : ∀n : ℕ,0<n →conj (A n)=A n)
    (hDir : ∀s : ℂ,3<s.re →L s=LSeries A s) (s : ℂ) : L s=conj (L (conj s)) := by
  have hf : AnalyticOnNhd ℂ L univ := hL.differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ (fun z => conj (L (conj z))) univ := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_univ
    intro z hz
    simpa only [Function.comp_def,conj_conj] using (hL (conj z)).conj_conj.differentiableWithinAt (s:=univ)
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (show (4:ℂ)∈univ from mem_univ _) ?_ (mem_univ s)
  refine eventually_of_mem ?_ (fun z (hz : 3<z.re) => ?_)
  · exact (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : 3<(4:ℂ).re)
  · change L z=conj (L (conj z))
    rw [hDir z hz,hDir (conj z) (by simpa using hz)]
    exact conjugate_series A hA z

lemma real_value {L : ℂ→ℂ} (hL : Differentiable ℂ L) (A : ℕ→ℂ)
    (hA : ∀n : ℕ,0<n →conj (A n)=A n)
    (hDir : ∀s : ℂ,3<s.re →L s=LSeries A s) (r : ℝ) :
    (L (r:ℂ)).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  simpa only [conj_ofReal] using (reflection hL A hA hDir (r:ℂ)).symm

end DirichletWeylBound.RealDirichletSeries
