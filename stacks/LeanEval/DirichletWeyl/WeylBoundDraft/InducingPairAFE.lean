module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingCharacterPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingPairGamma
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinAFE
public import LeanEval.DirichletWeyl.WeylBoundDraft.Conjugation

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.InducingPairAFE

open Complex

variable {q : ℕ}

theorem twist_ne_one [NeZero q] (χ μ ν : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hpair : μ * ν = χ ^ 2) (hlevel : μ.conductor * ν.conductor ∣ q) (hq : q ≠ 1) :
    χ * μ⁻¹ ≠ 1 := by
  intro h
  have hp := InducingCharacterPair.twist_isPrimitive χ μ ν hχ hpair hlevel
  rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hp
  exact hq hp.symm

/-- Literal shifted products are a norm square, with no spectral identification assumed. -/
theorem L_product [NeZero q] (χ μ ν : DirichletCharacter ℂ q) (hpair : μ * ν = χ ^ 2) (t : ℝ) :
    (χ * μ⁻¹).LFunction (1 / 2 + I * t) *
      (χ * ν⁻¹).LFunction (1 / 2 - I * t) =
        ((‖(χ * μ⁻¹).LFunction (1 / 2 + I * t)‖ ^ 2 : ℝ) : ℂ) := by
  rw [InducingCharacterPair.inverse_pair χ μ ν hpair]
  have hs : (1 / 2 - I * (t : ℂ) : ℂ) ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
  rw [LFunction_inv_eq_conj _ hs]
  have he : starRingEnd ℂ (1 / 2 - I * (t : ℂ)) = 1 / 2 + I * t := by
    simp [map_ofNat]
  rw [he, Complex.mul_conj]
  simp [Complex.sq_norm]

/-- The inducing convolution really is the primitive inverse-pair Hecke coefficient. -/
theorem coefficient_eq (χ μ ν : DirichletCharacter ℂ q) (hpair : μ * ν = χ ^ 2)
    (t : ℝ) :
    LSeries.convolution (EisensteinHecke.shifted q (χ * μ⁻¹) t)
      (EisensteinHecke.shifted q (χ * ν⁻¹) (-t)) =
        EisensteinHecke.coefficient q (χ * μ⁻¹) t := by
  rw [InducingCharacterPair.inverse_pair χ μ ν hpair]
  rfl

/-- The original, unchanged Gamma weights give a positive cubic AFE for every
even inducing pair fitting in the level. All four series indices are literal. -/
theorem norm_six_eq_series [NeZero q] (χ μ ν : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hpair : μ * ν = χ ^ 2) (hlevel : μ.conductor * ν.conductor ∣ q)
    (hq : q ≠ 1) (hμ : μ.Even) (t : ℝ) :
    ((‖(χ * μ⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6 : ℝ) : ℂ) =
      4 * ∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' n1 : ℕ+, ∑' n2 : ℕ+, ∑' n3 : ℕ+,
        EisensteinHecke.coefficient q (χ * μ⁻¹) t n1.val *
        EisensteinHecke.coefficient q (χ * μ⁻¹) t (n2.val*n3.val) /
          ((d.val.val : ℂ) * (Real.sqrt ((n1.val*n2.val*n3.val : ℕ) : ℝ) : ℂ)) *
        GL2AFEWeight.weight χ 1 t (n1.val/q) *
        GL2AFEWeight.weight χ 2 t (((d.val.val^2*n2.val*n3.val : ℕ) : ℝ)/(q : ℝ)^2) := by
  have h := EisensteinAFE.norm_six_eq_series (χ * μ⁻¹)
    (InducingCharacterPair.twist_isPrimitive χ μ ν hχ hpair hlevel)
    (twist_ne_one χ μ ν hχ hpair hlevel hq) t
  simpa only [InducingPairGamma.weight_eq χ μ hμ] using h

end DirichletWeylBound.InducingPairAFE
