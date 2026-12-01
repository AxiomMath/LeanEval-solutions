module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SeparatedResidueParameters
open Real

/-- A fractional power of a positive number below a majorant at least one. -/
theorem fractional_power {x B a : ℝ} (hx : 0 ≤ x) (hB : 1 ≤ B)
    (hxB : x ≤ B) (ha : 0 ≤ a) (ha1 : a ≤ 1) : x^a ≤ B := by
  calc
    _ ≤ B^a := Real.rpow_le_rpow hx hxB ha
    _ ≤ B := Real.rpow_le_self_of_one_le hB ha1

/-- All physical residue factors have a deliberately coarse polynomial conductor majorant. -/
theorem coefficient_bound {Q W X T H E L c : ℝ}
    (hQ : 1 ≤ Q) (_hW : 0 ≤ W) (hX : 0 ≤ X) (hT : 0 ≤ T) (hH : 0 ≤ H)
    (hE : 0 ≤ E) (hWup : W ≤ Q^5) (hXup : X ≤ Q^5) (hTup : T ≤ Q)
    (hHup : H ≤ 6*Q^4) (hEup : E ≤ 16*Q^(4*L+4)) (hc : c ≤ 1) :
    W*X^(1/2:ℝ)*T^3*H^15*E*Q^(c+1) ≤ 16*6^15*Q^(4*L+79) := by
  have hQ0 : 0 < Q := by linarith
  have hxp : X^(1/2:ℝ) ≤ Q^5 := fractional_power hX (one_le_pow₀ hQ) hXup (by norm_num) (by norm_num)
  have hcp : Q^(c+1) ≤ Q^2 := by
    calc
      _ ≤ Q^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
      _ = _ := Real.rpow_natCast Q 2
  calc
    _ ≤ Q^5*Q^5*Q^3*(6*Q^4)^15*(16*Q^(4*L+4))*Q^2 := by gcongr
    _ = 16*6^15*(Q^73*Q^(4*L+4)*Q^2) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast Q 73, ← Real.rpow_natCast Q 2,
        ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]
      congr 2
      push_cast
      ring

/-- Arbitrarily many integrations by parts beat any fixed polynomial conductor loss. -/
theorem exists_order (L : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ A : ℕ, 4*L+79 ≤ κ*(A:ℝ) := by
  obtain ⟨A,hA⟩ := exists_nat_ge ((4*L+79)/κ)
  exact ⟨A, by have := (div_le_iff₀ hκ).mp hA; nlinarith⟩

/-- Quantitative phase decay absorbs the complete polynomial residue prefactor. -/
theorem normalized_bound (A : ℕ) {Q R κ L D J z den : ℝ}
    (hQ : 1 ≤ Q) (hR : 0 < R) (hD : 0 ≤ D) (hJ : 0 ≤ J) (hz : 0 ≤ z)
    (hden : 1 ≤ den) (hphase : Q^κ ≤ R) (hA : 4*L+79 ≤ κ*(A:ℝ))
    (hb : R^A*z ≤ D*J*(16*6^15*Q^(4*L+79))) :
    z/den ≤ D*J*(16*6^15) := by
  have hQ0 : 0 < Q := by linarith
  have hpower : Q^(4*L+79) ≤ R^A := by
    calc
      _ ≤ Q^(κ*(A:ℝ)) := Real.rpow_le_rpow_of_exponent_le hQ hA
      _ = (Q^κ)^A := Real.rpow_mul_natCast hQ0.le κ A
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hQ0.le _) hphase A
  have hzup : z ≤ D*J*(16*6^15) := by
    apply (mul_le_mul_iff_left₀ (pow_pos hR A)).mp
    calc
      z*R^A = R^A*z := by ring
      _ ≤ D*J*(16*6^15*Q^(4*L+79)) := hb
      _ ≤ D*J*(16*6^15*R^A) := by gcongr
      _ = _ := by ring
  exact (div_le_self hz hden).trans hzup

end DirichletWeylBound.SeparatedResidueParameters
