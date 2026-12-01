module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SelectedGammaUncompletion
open Complex

/-- The shift is the parity of the actual twisted vector, not necessarily that of its character. -/
def shift (δ : Bool) : ℂ := if δ then 1 else 0

/-- Gamma pair for any complex spectral order and either actual twist parity. -/
def gammaPair (δ : Bool) (ν s : ℂ) : ℂ :=
  Gammaℝ (s+shift δ+ν)*Gammaℝ (s+shift δ-ν)

/-- Inverse-gamma uncompletion retaining the genuinely selected parity and order. -/
def uncomplete (q : ℕ) (δ : Bool) (ν : ℂ) (Λ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (q:ℂ)^(-s)*(Gammaℝ (s+shift δ+ν))⁻¹*(Gammaℝ (s+shift δ-ν))⁻¹*Λ s

/-- The inverse-Gamma expression is entire, also for exceptional complex spectral orders. -/
theorem differentiable (q : ℕ) [NeZero q] (δ : Bool) (ν : ℂ) {Λ : ℂ → ℂ}
    (hΛ : Differentiable ℂ Λ) : Differentiable ℂ (uncomplete q δ ν Λ) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  unfold uncomplete
  exact (((differentiable_neg.const_cpow (Or.inl hq)).mul
    (differentiable_Gammaℝ_inv.comp ((differentiable_id.add_const (shift δ)).add_const ν))).mul
    (differentiable_Gammaℝ_inv.comp ((differentiable_id.add_const (shift δ)).sub_const ν))).mul hΛ

/-- A right half-plane on which both selected Gamma factors are nonzero. -/
theorem gamma_nonzero (δ : Bool) {ν s : ℂ} (hs : |ν.re|<s.re) :
    Gammaℝ (s+shift δ+ν)≠0 ∧ Gammaℝ (s+shift δ-ν)≠0 := by
  have hp : -ν.re≤|ν.re| := neg_le_abs _
  have hm : ν.re≤|ν.re| := le_abs_self _
  have hδ : 0≤(shift δ).re := by cases δ <;> norm_num [shift]
  constructor <;> apply Gammaℝ_ne_zero_of_re_pos <;>
    simp only [add_re,sub_re] <;> linarith

/-- Reconstruction for the actual parity, without an assumption that it equals character parity. -/
theorem recomplete (q : ℕ) [NeZero q] (δ : Bool) (ν : ℂ) (Λ : ℂ → ℂ)
    {s : ℂ} (hs : |ν.re|<s.re) :
    (q:ℂ)^s*gammaPair δ ν s*uncomplete q δ ν Λ s=Λ s := by
  obtain ⟨hp,hm⟩ := gamma_nonzero δ hs
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hqs : (q:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  unfold gammaPair uncomplete
  rw [Complex.cpow_neg]
  field_simp

/-- A proved right-Mellin formula identifies the selected uncompletion with its Dirichlet series. -/
theorem uncomplete_of_completed (q : ℕ) [NeZero q] (δ : Bool) (ν : ℂ)
    (Λ L : ℂ → ℂ) {s : ℂ} (hs : |ν.re|<s.re)
    (h : Λ s=(q:ℂ)^s*gammaPair δ ν s*L s) : uncomplete q δ ν Λ s=L s := by
  obtain ⟨hp,hm⟩ := gamma_nonzero δ hs
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hqs : (q:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  unfold uncomplete
  rw [h,gammaPair,Complex.cpow_neg]
  field_simp

/-- A vanishing actual completion gives a zero uncompleted value even at a Gamma zero. -/
theorem zero_of_completed_zero (q : ℕ) (δ : Bool) (ν : ℂ) (Λ : ℂ → ℂ) (s : ℂ)
    (h : Λ s=0) : uncomplete q δ ν Λ s=0 := by simp only [uncomplete,h,mul_zero]

/-- The actual negative functional equation forces the central value of the selected L-function to vanish. -/
theorem central_zero (q : ℕ) (δ : Bool) (ν : ℂ) (Λ : ℂ → ℂ)
    (hFE : ∀ s : ℂ, Λ (1-s)= -Λ s) : uncomplete q δ ν Λ (1/2)=0 := by
  apply zero_of_completed_zero q δ ν Λ
  have hh := hFE (1/2)
  rw [show (1-(1/2:ℂ))=1/2 by ring] at hh
  linear_combination (1/2:ℂ)*hh

end DirichletWeylBound.SelectedGammaUncompletion
