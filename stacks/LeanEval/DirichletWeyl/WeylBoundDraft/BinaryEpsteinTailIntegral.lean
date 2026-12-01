module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaNormalizedBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinTailIntegral
open Complex UpperHalfPlane MeasureTheory Set Filter Topology
open BinaryThetaFEPair BinaryThetaDecay BinaryThetaNormalizedBounds
variable (q : ℕ) [NeZero q]

/-- The actual theta tail Mellin integral over x>1, with original q-normalization. -/
def value (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 1,(x:ℂ)^(s-1)*(normalized q A z x-zeroTerm q A)

lemma integrable_majorant {C k B : ℝ} (hk : 0<k) :
    IntegrableOn (fun x : ℝ=>C*(x^max B 0*Real.exp (-k*x))) (Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by linarith [le_max_right B 0] : -1<max B 0) (by norm_num : (0:ℝ)<1) hk
  simpa only [IntegrableOn,Real.rpow_one] using! (h.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))).const_mul C

lemma integrand_bound (A : (Fin 2→Fin q)→ℂ) {z : ℍ} {s : ℂ} {C k B x : ℝ}
    (_hC : 0≤C) (hx : 1≤x) (hs : s.re≤B)
    (hbound : ‖normalized q A z x-zeroTerm q A‖≤C*Real.exp (-k*x)) :
    ‖(x:ℂ)^(s-1)*(normalized q A z x-zeroTerm q A)‖≤
      C*(x^max B 0*Real.exp (-k*x)) := by
  have hx0 : 0<x := lt_of_lt_of_le (by norm_num) hx
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hp : x^(s-1).re≤x^max B 0 := by
    apply Real.rpow_le_rpow_of_exponent_le hx
    simp only [sub_re,one_re]
    linarith [le_max_left B 0]
  exact (mul_le_mul hp hbound (norm_nonneg _) (Real.rpow_nonneg hx0.le _)).trans_eq (by ring)

lemma continuousOn_integrand (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    ContinuousOn (fun x : ℝ=>(x:ℂ)^(s-1)*(normalized q A z x-zeroTerm q A)) (Ioi 1) := by
  apply ContinuousOn.mul
  · apply Complex.continuous_ofReal.continuousOn.cpow_const
    intro x hx
    exact Or.inl (show 0<(x:ℂ).re from lt_trans zero_lt_one hx)
  · exact ((BinaryThetaFEPair.continuousOn q A z).mono
      (Ioi_subset_Ioi (by norm_num))).sub continuousOn_const

lemma integrable_integrand (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    IntegrableOn (fun x : ℝ=>(x:ℂ)^(s-1)*(normalized q A z x-zeroTerm q A)) (Ioi 1) := by
  obtain ⟨C,k,hC,hk,hbound⟩ := compact_tail q A (K:={z}) isCompact_singleton
  apply (integrable_majorant (C:=C) (B:=s.re) hk).mono'
    ((continuousOn_integrand q A z s).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact integrand_bound q A hC hx.le le_rfl (hbound z (mem_singleton z) x hx.le)

lemma continuousOn_value (A : (Fin 2→Fin q)→ℂ) {K : Set ℍ} (hK : IsCompact K) (B : ℝ) :
    ContinuousOn (fun p : ℍ × ℂ =>value q A p.1 p.2) (K×ˢ{s : ℂ | s.re≤B}) := by
  obtain ⟨C,k,hC,hk,hbound⟩ := compact_tail q A hK
  unfold value
  apply continuousOn_of_dominated (bound:=fun x : ℝ=>C*(x^max B 0*Real.exp (-k*x)))
  · intro p hp
    exact (continuousOn_integrand q A p.1 p.2).aestronglyMeasurable measurableSet_Ioi
  · intro p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact integrand_bound q A hC hx.le hp.2 (hbound p.1 hp.1 x hx.le)
  · exact integrable_majorant hk
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0<x := lt_trans zero_lt_one hx
    apply Continuous.continuousOn
    have htheta : Continuous (fun p : ℍ × ℂ =>normalized q A p.1 x) :=
      (continuous_spatial q A hx0).comp continuous_fst
    apply Continuous.mul _ (htheta.sub continuous_const)
    exact (continuous_snd.sub continuous_const).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))

lemma continuous_value (A : (Fin 2→Fin q)→ℂ) :
    Continuous (fun p : ℍ × ℂ =>value q A p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨K,hK,hp⟩ := exists_compact_mem_nhds p.1
  apply (continuousOn_value q A hK (p.2.re+1)).continuousAt
  have hs : {s : ℂ | s.re≤p.2.re+1}∈𝓝 p.2 :=
    Complex.continuous_re.continuousAt.preimage_mem_nhds
      (Iic_mem_nhds (by linarith : p.2.re<p.2.re+1))
  change K×ˢ{s : ℂ | s.re≤p.2.re+1}∈𝓝 (p.1,p.2)
  rw [nhds_prod_eq]
  exact Filter.prod_mem_prod hp hs

end DirichletWeylBound.BinaryEpsteinTailIntegral
