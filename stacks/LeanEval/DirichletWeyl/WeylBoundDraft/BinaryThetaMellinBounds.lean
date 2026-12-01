module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinTailIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaMellinBounds
open Complex UpperHalfPlane MeasureTheory Set
open BinaryThetaFEPair BinaryThetaDecay BinaryThetaInversion
variable (q : ℕ) [NeZero q]

/-- Uniform control of the genuine theta tail near zero, obtained from its actual FE. -/
lemma compact_small (A : (Fin 2→Fin q)→ℂ) {K : Set ℍ} (hK : IsCompact K) :
    ∃C : ℝ,0≤C ∧ ∀z∈K,∀t : ℝ,0<t→t≤1→
      ‖normalized q A z t-zeroTerm q A‖≤C/t := by
  obtain ⟨D,k,hD,hk,hbound⟩ := BinaryThetaNormalizedBounds.compact_tail q (transform q A) hK
  let B := D+‖zeroTerm q (transform q A)‖
  let C := ‖(q:ℂ)⁻¹‖*B+‖zeroTerm q A‖
  refine ⟨C,by dsimp [C,B];positivity,?_⟩
  intro z hz t ht ht1
  have hi : 1≤t⁻¹ := (one_le_inv₀ ht).mpr ht1
  have hb : ‖normalized q (transform q A) z t⁻¹‖≤B := by
    calc
      _≤‖normalized q (transform q A) z t⁻¹-zeroTerm q (transform q A)‖+
          ‖zeroTerm q (transform q A)‖ := norm_le_norm_sub_add _ _
      _≤D*Real.exp (-k*t⁻¹)+‖zeroTerm q (transform q A)‖ := add_le_add (hbound z hz _ hi) le_rfl
      _≤B := by
        dsimp [B]
        apply add_le_add _ le_rfl
        exact mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (inv_nonneg.mpr ht.le)))
  have he := inversion q A z (inv_pos.mpr ht)
  rw [one_div,inv_inv] at he
  calc
    _≤‖normalized q A z t‖+‖zeroTerm q A‖ := norm_sub_le _ _
    _≤(‖(q:ℂ)⁻¹‖*t⁻¹)*B+‖zeroTerm q A‖ := by
      rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0≤‖(q:ℂ)⁻¹‖*t⁻¹)) le_rfl
    _≤(‖(q:ℂ)⁻¹‖*t⁻¹)*B+‖zeroTerm q A‖*t⁻¹ := by
      exact add_le_add le_rfl (le_mul_of_one_le_right (norm_nonneg _) hi)
    _=C/t := by dsimp [C];ring

/-- An actual integrable Mellin envelope uniform on any compact spatial set. -/
lemma compact_majorant (A : (Fin 2→Fin q)→ℂ) {K : Set ℍ} (hK : IsCompact K)
    {s : ℂ} (hs : 1<s.re) :
    ∃g : ℝ→ℝ,IntegrableOn g (Ioi 0) ∧ ∀z∈K,∀t : ℝ,0<t→
      ‖(t:ℂ)^(s-1)*(normalized q A z t-zeroTerm q A)‖≤g t := by
  obtain ⟨C,hC,hsmall⟩ := compact_small q A hK
  obtain ⟨D,k,hD,hk,hlarge⟩ := BinaryThetaNormalizedBounds.compact_tail q A hK
  let g : ℝ→ℝ := fun t=>if t≤1 then C*t^(s.re-2) else D*(t^max s.re 0*Real.exp (-k*t))
  refine ⟨g,?_,?_⟩
  · have h0 : IntegrableOn (fun t : ℝ=>C*t^(s.re-2)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).mpr (by linarith)).const_mul C
    have h1 := BinaryEpsteinTailIntegral.integrable_majorant (C:=D) (B:=s.re) hk
    have hg0 : IntegrableOn g (Ioc 0 1) := h0.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [g,ite_eq_left ht.2])
    have hg1 : IntegrableOn g (Ioi 1) := h1.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [g,ite_eq_right (not_le.mpr (show 1<t from ht))])
    have he : Ioc (0:ℝ) 1∪Ioi 1=Ioi 0 := by
      ext t
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (h|h)
        · exact h.1
        · linarith
      · intro h
        by_cases ht : t≤1
        · exact Or.inl ⟨h,ht⟩
        · exact Or.inr (lt_of_not_ge ht)
    rw [←he]
    exact hg0.union hg1
  · intro z hz t ht
    by_cases ht1 : t≤1
    · dsimp only [g]
      rw [ite_eq_left ht1,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht]
      simp only [sub_re,one_re]
      calc
        _≤t^(s.re-1)*(C/t) := mul_le_mul_of_nonneg_left (hsmall z hz t ht ht1) (Real.rpow_nonneg ht.le _)
        _=C*t^(s.re-2) := by
          rw [div_eq_mul_inv,←Real.rpow_neg_one,show t^(s.re-1)*(C*t^(-1:ℝ))=C*(t^(s.re-1)*t^(-1:ℝ)) by ring,
            ←Real.rpow_add ht]
          congr 2
          ring
    · dsimp only [g]
      rw [ite_eq_right ht1]
      exact BinaryEpsteinTailIntegral.integrand_bound q A (s:=s) hD (le_of_not_ge ht1) le_rfl (hlarge z hz t (le_of_not_ge ht1))

end DirichletWeylBound.BinaryThetaMellinBounds
