module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaRegularity
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaFEPair
open Complex UpperHalfPlane MeasureTheory Set Filter Asymptotics
open BinaryPeriodicTheta BinaryThetaInversion BinaryThetaDecay
open scoped Topology

variable (q : ℕ) [NeZero q]

/-- Canonical level normalization puts the reciprocal theta parameter at 1/x. -/
def normalized (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (x : ℝ) : ℂ := theta q A z (x/q)

lemma continuousOn (A : (Fin 2→Fin q)→ℂ) (z : ℍ) :
    ContinuousOn (normalized q A z) (Ioi 0) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  exact (BinaryThetaRegularity.continuousOn q A z).comp
    (continuous_id.div_const (q:ℝ)).continuousOn (fun x hx=>div_pos hx hq)

lemma rapid (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (r : ℝ) :
    (fun x : ℝ=>normalized q A z x-zeroTerm q A)=O[atTop] (fun x : ℝ=>x^r) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have h := (BinaryThetaRegularity.rapid q A z r).comp_tendsto (tendsto_id.atTop_div_const hq)
  have hp : (fun x : ℝ=>(x/q)^r)=O[atTop] (fun x : ℝ=>x^r) := by
    apply isBigO_iff.mpr
    refine ⟨((q:ℝ)^r)⁻¹,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hx0 : 0≤x := by linarith
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (div_nonneg hx0 hq.le) _),
      abs_of_nonneg (Real.rpow_nonneg hx0 _),Real.div_rpow hx0 hq.le,div_eq_mul_inv,mul_comm]
  exact h.trans hp

lemma inversion (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {x : ℝ} (hx : 0<x) :
    normalized q A z (1/x)=((q:ℂ)⁻¹*(x:ℂ))*normalized q (transform q A) z x := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hqC : (q:ℂ)≠0 := by exact_mod_cast (NeZero.ne q)
  have hxC : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx.ne'
  unfold normalized
  rw [theta_inversion q A z (div_pos (one_div_pos.mpr hx) hq)]
  rw [show 1/((q:ℝ)^2*((1/x)/(q:ℝ)))=x/q by field_simp]
  congr 1
  push_cast
  field_simp

/-- An actual Mathlib FE pair, produced from the genuine binary theta sum and its proved tails. -/
def pair (A : (Fin 2→Fin q)→ℂ) (z : ℍ) : WeakFEPair ℂ where
  f := normalized q A z
  g := normalized q (transform q A) z
  k := 1
  ε := (q:ℂ)⁻¹
  f₀ := zeroTerm q A
  g₀ := zeroTerm q (transform q A)
  hf_int := (continuousOn q A z).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn q (transform q A) z).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := inv_ne_zero (by exact_mod_cast NeZero.ne q)
  h_feq x hx := by simpa only [Real.rpow_one,smul_eq_mul] using inversion q A z hx
  hf_top := rapid q A z
  hg_top := rapid q (transform q A) z

end DirichletWeylBound.BinaryThetaFEPair
