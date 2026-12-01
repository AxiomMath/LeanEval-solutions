module
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedGammaUncompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.OrdinaryMaassParameter
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalMaassParameter
public import Mathlib.Tactic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SelectedCentralGammaPositive
open Complex SelectedGammaUncompletion
local notation "conj" => starRingEnd ℂ

lemma gamma_real (r : ℝ) :
    Gammaℝ (r:ℂ)=((Real.pi^(-r/2)*Real.Gamma (r/2)):ℝ) := by
  rw [Gammaℝ_def]
  have he : -(r:ℂ)/2=((-r/2:ℝ):ℂ) := by push_cast;ring
  rw [he,←Complex.ofReal_cpow Real.pi_pos.le]
  have he' : (r:ℂ)/2=((r/2:ℝ):ℂ) := by push_cast;ring
  rw [he',Complex.Gamma_ofReal,←ofReal_mul]

lemma gamma_positive {r : ℝ} (hr : 0<r) : (Gammaℝ (r:ℂ)).im=0 ∧ 0<(Gammaℝ (r:ℂ)).re := by
  rw [gamma_real]
  simp only [ofReal_im,ofReal_re,true_and]
  exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))

lemma gamma_conjugate (z : ℂ) : Gammaℝ (conj z)=conj (Gammaℝ z) := by
  rw [Gammaℝ_def,Gammaℝ_def,map_mul,←Gamma_conj]
  congr 1
  · simpa only [map_div₀,map_neg,map_ofNat,conj_conj,conj_ofReal] using
      Complex.conj_cpow (Real.pi:ℂ) (-conj z/2)
        (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le];exact Real.pi_ne_zero.symm)
  · simp only [map_div₀,map_ofNat]

lemma pair_ordinary (δ : Bool) (t : ℝ) :
    (gammaPair δ (I*(t:ℂ)) (1/2)).im=0 ∧ 0<(gammaPair δ (I*(t:ℂ)) (1/2)).re := by
  have he : (1/2:ℂ)+shift δ-I*(t:ℂ)=conj ((1/2:ℂ)+shift δ+I*(t:ℂ)) := by
    cases δ <;> norm_num [shift,map_add,map_div₀,map_mul,map_ofNat,sub_eq_add_neg]
  have hg : Gammaℝ ((1/2:ℂ)+shift δ+I*(t:ℂ))≠0 := by
    apply Gammaℝ_ne_zero_of_re_pos
    cases δ <;> norm_num [shift]
  rw [gammaPair,he,gamma_conjugate,mul_conj]
  simp only [ofReal_im,ofReal_re,true_and]
  exact normSq_pos.mpr hg

lemma pair_exceptional (δ : Bool) {ν : ℝ} (hν : |ν|<1/2) :
    (gammaPair δ (ν:ℂ) (1/2)).im=0 ∧ 0<(gammaPair δ (ν:ℂ) (1/2)).re := by
  have hδ : 0≤(shift δ).re := by cases δ <;> norm_num [shift]
  have heδ : shift δ=((shift δ).re:ℂ) := by cases δ <;> norm_num [shift]
  have hp : 0<1/2+(shift δ).re+ν := by have h:=abs_lt.mp hν;linarith
  have hm : 0<1/2+(shift δ).re-ν := by have h:=abs_lt.mp hν;linarith
  have he₁ : (1/2:ℂ)+shift δ+(ν:ℂ)=((1/2+(shift δ).re+ν:ℝ):ℂ) := by rw [heδ];push_cast;simp only [ofReal_re]
  have he₂ : (1/2:ℂ)+shift δ-(ν:ℂ)=((1/2+(shift δ).re-ν:ℝ):ℂ) := by rw [heδ];push_cast;simp only [ofReal_re]
  have h₁:=gamma_positive hp
  have h₂:=gamma_positive hm
  rw [gammaPair,he₁,he₂]
  simp only [mul_im,mul_re,h₁.1,h₂.1,mul_zero,zero_mul,add_zero,sub_zero,true_and]
  exact mul_pos h₁.2 h₂.2

/-- The genuine selected central Gamma pair is strictly positive for every positive spectral value. -/
lemma canonical (δ : Bool) {lam : ℝ} (hlam : 0<lam) :
    (gammaPair δ (Complex.sqrt (1/4-(lam:ℂ))) (1/2)).im=0 ∧
      0<(gammaPair δ (Complex.sqrt (1/4-(lam:ℂ))) (1/2)).re := by
  by_cases h : 1/4≤lam
  · rw [OrdinaryMaassParameter.canonical_order h]
    exact pair_ordinary δ _
  · rw [ExceptionalMaassParameter.canonical_order (le_of_not_ge h)]
    exact pair_exceptional δ (ExceptionalMaassParameter.abs_parameter_lt_half hlam (le_of_not_ge h))

end DirichletWeylBound.SelectedCentralGammaPositive
