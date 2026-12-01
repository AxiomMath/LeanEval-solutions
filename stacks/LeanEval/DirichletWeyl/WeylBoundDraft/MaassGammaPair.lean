module
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.MaassGammaPair
open Complex
variable {q : ℕ}

/-- The exact pair of real Gamma factors, valid also for exceptional complex orders. -/
theorem gammaReal_pair (s ν : ℂ) :
    Gammaℝ (s+ν)*Gammaℝ (s-ν)=(Real.pi:ℂ)^(-s)*Gamma ((s+ν)/2)*Gamma ((s-ν)/2) := by
  rw [Gammaℝ_def,Gammaℝ_def]
  have hp : (Real.pi:ℂ)^(-(s+ν)/2)*(Real.pi:ℂ)^(-(s-ν)/2)=(Real.pi:ℂ)^(-s) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
    congr 1
    ring
  calc
    _ = ((Real.pi:ℂ)^(-(s+ν)/2)*(Real.pi:ℂ)^(-(s-ν)/2))*Gamma ((s+ν)/2)*Gamma ((s-ν)/2) := by ring
    _ = _ := by rw [hp]

/-- Even character parity contributes no Gamma shift. -/
theorem even_pair (χ : DirichletCharacter ℂ q) (hχ : χ.Even) (s ν : ℂ) :
    χ.gammaFactor (s+ν)*χ.gammaFactor (s-ν)=
      (Real.pi:ℂ)^(-s)*Gamma ((s+ν)/2)*Gamma ((s-ν)/2) := by
  rw [hχ.gammaFactor_def,hχ.gammaFactor_def,gammaReal_pair]

/-- Odd character parity contributes both Gamma shifts and one extra inverse power of pi. -/
theorem odd_pair (χ : DirichletCharacter ℂ q) (hχ : χ.Odd) (s ν : ℂ) :
    χ.gammaFactor (s+ν)*χ.gammaFactor (s-ν)=
      (Real.pi:ℂ)^(-(s+1))*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2) := by
  rw [hχ.gammaFactor_def,hχ.gammaFactor_def]
  rw [show s+ν+1=s+1+ν from by ring,show s-ν+1=s+1-ν from by ring,gammaReal_pair]

/-- The conductor prefactor differs from the GL2 convention by exactly sqrt Q. -/
theorem conductor_shift {Q : ℝ} (hQ : 0<Q) (s : ℂ) :
    (Real.sqrt Q:ℂ)*(Q:ℂ)^(s-1/2)=(Q:ℂ)^s := by
  have hh : (Q:ℂ)^(1/2:ℂ)=(Real.sqrt Q:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hQ.le]
    norm_num
  rw [← hh,← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hQ.ne')]
  congr 1
  ring

/-- The extra odd Gamma shift accounts for exactly one factor of pi. -/
theorem pi_shift (s : ℂ) : (Real.pi:ℂ)^(-s)/(Real.pi:ℂ)=(Real.pi:ℂ)^(-(s+1)) := by
  rw [div_eq_mul_inv,← Complex.cpow_neg_one,← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
  congr 1
  ring

end DirichletWeylBound.MaassGammaPair
