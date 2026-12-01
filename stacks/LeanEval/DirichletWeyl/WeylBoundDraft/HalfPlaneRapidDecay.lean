module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HalfPlaneRapidDecay
open UpperHalfPlane Complex

/-- Uniform rapid decay on the full horizontal band containing the modular fundamental domain. -/
def Rapid (F : ℍ → ℂ) : Prop := ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im^n*‖F τ‖ ≤ C

lemma Rapid.add {F G : ℍ → ℂ} (hF : Rapid F) (hG : Rapid G) : Rapid (fun τ => F τ+G τ) := by
  intro n
  obtain ⟨A,hA,ha⟩ := hF n
  obtain ⟨B,hB,hb⟩ := hG n
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro τ hτ
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg τ.im_pos.le n)).trans
    (by rw [mul_add];exact add_le_add (ha τ hτ) (hb τ hτ))

lemma Rapid.polynomial_mul {F : ℍ → ℂ} (hF : Rapid F) (g : ℍ → ℂ)
    (d : ℕ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ τ : ℍ, 1/2 ≤ τ.im → ‖g τ‖ ≤ B*τ.im^d) :
    Rapid (fun τ => g τ*F τ) := by
  intro n
  obtain ⟨C,hC,hc⟩ := hF (n+d)
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro τ hτ
  rw [norm_mul]
  calc
    _ ≤ τ.im^n*((B*τ.im^d)*‖F τ‖) := by gcongr;exact hg τ hτ
    _ = B*(τ.im^(n+d)*‖F τ‖) := by rw [pow_add];ring
    _ ≤ B*C := mul_le_mul_of_nonneg_left (hc τ hτ) hB

lemma Rapid.const_mul {F : ℍ → ℂ} (hF : Rapid F) (c : ℂ) : Rapid (fun τ => c*F τ) :=
  hF.polynomial_mul (fun _ => c) 0 (norm_nonneg c) (fun τ _ => by simp)

lemma Rapid.star {F : ℍ → ℂ} (hF : Rapid F) : Rapid (fun τ => star (F τ)) := by
  simpa only [Rapid,norm_star] using hF

lemma Rapid.bounded {F : ℍ → ℂ} (hF : Rapid F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → ‖F τ‖ ≤ C := by
  simpa only [pow_zero,one_mul] using hF 0

lemma sqrt_le_twice {v : ℝ} (hv : 1/2 ≤ v) : Real.sqrt v ≤ 2*v := by
  have hv0 : 0 ≤ v := by linarith
  have hs := Real.sq_sqrt hv0
  have hp := Real.sqrt_nonneg v
  nlinarith

lemma sqrt_le_four_sq {v : ℝ} (hv : 1/2 ≤ v) : Real.sqrt v ≤ 4*v^2 := by
  have hs := sqrt_le_twice hv
  nlinarith [sq_nonneg (v-1/2)]

lemma oddFactor_le_two_sq {v : ℝ} (hv : 1/2 ≤ v) : v*Real.sqrt v ≤ 2*v^2 := by
  have h := mul_le_mul_of_nonneg_left (sqrt_le_twice hv) (by linarith : 0 ≤ v)
  nlinarith

lemma Rapid.sqrt_mul {F : ℍ → ℂ} (hF : Rapid F) : Rapid (fun τ => (Real.sqrt τ.im : ℂ)*F τ) := by
  apply hF.polynomial_mul _ 2 (by norm_num : (0:ℝ) ≤ 4)
  intro τ hτ
  simpa only [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using sqrt_le_four_sq hτ

lemma Rapid.oddFactor_mul {F : ℍ → ℂ} (hF : Rapid F) :
    Rapid (fun τ => ((τ.im:ℂ)*(Real.sqrt τ.im:ℂ))*F τ) := by
  apply hF.polynomial_mul _ 2 (by norm_num : (0:ℝ) ≤ 2)
  intro τ hτ
  simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg τ.im_pos.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] using oddFactor_le_two_sq hτ

end DirichletWeylBound.HalfPlaneRapidDecay
