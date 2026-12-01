module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeFourierPoints
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicFourierAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeFourier
open MeasureTheory PrimeHeckeFourierPoints PeriodicFourierTransfer
open KloostermanCosets

/-- The literal Fourier mode at infinity for an actual upper-half-plane function. -/
def mode (F : UpperHalfPlane → ℂ) (n : ℤ) (y : ℝ) : ℂ := coeff (line F y) n

/-- Exact prime Hecke action on the literal negative-phase Fourier modes. -/
theorem apply_mode (p : ℕ) [Fact p.Prime] {q : ℕ} (χ : DirichletCharacter ℂ q)
    {F : UpperHalfPlane → ℂ} (hF : ∀ (n : ℤ) z, F (translation n • z)=F z)
    (n : ℤ) {y : ℝ} (hy : 0 < y)
    (hf : IntegrableOn (line F (y/p)) (Set.Ico (0:ℝ) 1))
    (hg : IntegrableOn (line F ((p:ℝ)*y)) (Set.Ico (0:ℝ) 1)) :
    mode (PrimeHeckeAction.apply p χ F) n y =
      (Real.sqrt p:ℂ)*mode F ((p:ℤ)*n) (y/p)+
        (Real.sqrt p:ℂ)⁻¹*(χ⁻¹ (p:ZMod q))^2*
          (if (p:ℤ) ∣ n then mode F (n/(p:ℤ)) ((p:ℝ)*y) else 0) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he : line (PrimeHeckeAction.apply p χ F) y = fun x => (Real.sqrt p:ℂ)⁻¹*
      ((∑ b : ZMod p, line F (y/p) ((x+b.val)/p))+
        (χ⁻¹ (p:ZMod q))^2*line F ((p:ℝ)*y) ((p:ℝ)*x)) :=
    funext (fun x => line_apply p χ F y x hy)
  unfold mode
  rw [he,coeff_action p (line_periodic hF (div_pos hy hp)) hf
    (line_periodic hF (mul_pos hp hy)) hg]
  have hs : (Real.sqrt p:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have hsq : (Real.sqrt p:ℂ)^2=(p:ℂ) := by exact_mod_cast Real.sq_sqrt hp.le
  have hc : (Real.sqrt p:ℂ)⁻¹*(p:ℂ)=(Real.sqrt p:ℂ) := by
    rw [← hsq,pow_two,← mul_assoc,inv_mul_cancel₀ hs,one_mul]
  rw [mul_add,← mul_assoc,hc,mul_assoc]

end DirichletWeylBound.PrimeHeckeFourier
