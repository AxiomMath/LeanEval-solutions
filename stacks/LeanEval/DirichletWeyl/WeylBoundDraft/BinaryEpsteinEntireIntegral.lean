module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinTailIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinEntireIntegral
open Complex UpperHalfPlane MeasureTheory Set Filter Topology
open BinaryThetaFEPair BinaryThetaDecay BinaryThetaInversion BinaryEpsteinTailIntegral
variable (q : ℕ) [NeZero q]

/-- The original normalized theta tail extended by zero below one. -/
def tail (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (x : ℝ) : ℂ :=
  (Ioi 1).indicator (fun x=>normalized q A z x-zeroTerm q A) x

lemma integrand_tail (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) (x : ℝ) :
    (x:ℂ)^(s-1)*tail q A z x=
      (Ioi 1).indicator (fun x : ℝ=>(x:ℂ)^(s-1)*(normalized q A z x-zeroTerm q A)) x :=
by
  unfold tail
  exact (indicator_mul_right (Ioi 1) (fun x : ℝ=>(x:ℂ)^(s-1))
    (fun x=>normalized q A z x-zeroTerm q A) (i:=x)).symm

lemma mellinConvergent_tail (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    MellinConvergent (tail q A z) s := by
  unfold MellinConvergent
  simp only [smul_eq_mul,integrand_tail]
  rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))]
  exact integrable_integrand q A z s

lemma mellin_tail (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    mellin (tail q A z) s=value q A z s := by
  unfold mellin
  simp only [smul_eq_mul,integrand_tail]
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))]
  rfl

lemma modified_eq (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {x : ℝ} (hx : 0<x) :
    (pair q A z).f_modif x=tail q A z x+
      (q:ℂ)⁻¹*((x:ℂ)^(-1:ℂ)*tail q (transform q A) z x⁻¹) := by
  have hxi : 0<x⁻¹ := inv_pos.mpr hx
  have hp : (x:ℂ)^(-1:ℂ)=(x:ℂ)⁻¹ := by rw [cpow_neg,cpow_one]
  rw [WeakFEPair.f_modif]
  change (Ioi 1).indicator (fun x=>normalized q A z x-zeroTerm q A) x+
    (Ioo 0 1).indicator (fun x=>normalized q A z x-
      ((q:ℂ)⁻¹*((x^(-(1:ℝ)):ℝ):ℂ))*zeroTerm q (transform q A)) x=_
  rw [hp]
  by_cases h1 : 1<x
  · have hni : ¬1<x⁻¹ := not_lt.mpr ((inv_lt_one₀ hx).mpr h1).le
    have hn1 : ¬x<1 := not_lt.mpr h1.le
    simp [tail,Set.indicator,h1,hni,hn1]
  · by_cases he : x=1
    · subst x
      simp [tail]
    · have hlt : x<1 := lt_of_le_of_ne (le_of_not_gt h1) he
      have hi : 1<x⁻¹ := (one_lt_inv₀ hx).mpr hlt
      have hfe := BinaryThetaFEPair.inversion q A z hxi
      rw [one_div,inv_inv] at hfe
      simp only [tail,Set.indicator,mem_Ioi,mem_Ioo,h1,hx,hlt,hi,and_self,
        ite_true,ite_false,zero_add,Real.rpow_neg_one,Complex.ofReal_inv]
      rw [hfe,Complex.ofReal_inv]
      ring

lemma mellinConvergent_reflected (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    MellinConvergent (fun x : ℝ=>(q:ℂ)⁻¹*((x:ℂ)^(-1:ℂ)*tail q A z x⁻¹)) s := by
  apply MellinConvergent.const_smul (𝕜:=ℂ)
  apply (MellinConvergent.cpow_smul (a:=(-1:ℂ))).mpr
  have h : MellinConvergent (fun x : ℝ=>tail q A z (x^(-1:ℝ))) (s+(-1)) := by
    apply (MellinConvergent.comp_rpow (by norm_num : (-1:ℝ)≠0)).mpr
    exact mellinConvergent_tail q A z _
  simpa only [Real.rpow_neg_one] using h

/-- Exact two-tail representation of the genuine entire theta completion, with the original dual
coefficient and q inverse factor. No zero-vector or pole terms have been discarded. -/
lemma entire_eq (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    BinaryEpsteinContinuation.entire q A z s=
      value q A z s+(q:ℂ)⁻¹*value q (transform q A) z (1-s) := by
  change mellin (pair q A z).f_modif s=_
  have he : mellin (pair q A z).f_modif s=
      mellin (fun x : ℝ=>tail q A z x+(q:ℂ)⁻¹*((x:ℂ)^(-1:ℂ)*tail q (transform q A) z x⁻¹)) s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [modified_eq q A z hx]
  rw [he,(hasMellin_add (mellinConvergent_tail q A z s)
    (mellinConvergent_reflected q (transform q A) z s)).2,mellin_tail]
  change _+mellin (fun x=>(q:ℂ)⁻¹ • ((x:ℂ)^(-1:ℂ) • tail q (transform q A) z x⁻¹)) s=_
  rw [mellin_const_smul,mellin_cpow_smul,mellin_comp_inv,mellin_tail]
  have hex : -(s+(-1:ℂ))=1-s := by ring
  rw [hex]
  rfl

end DirichletWeylBound.BinaryEpsteinEntireIntegral
