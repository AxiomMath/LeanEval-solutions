module
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.CuspTransporterScalar
open Complex

/-- A row of a real Mobius matrix is quantitatively recovered from its value at positive height. -/
theorem row_coefficients_le {a M r s : ℝ} {z : ℂ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hz : a ≤ z.im) (hx : |z.re| ≤ 1) (hM : 0 ≤ M)
    (h : ‖(r:ℂ)*z+(s:ℂ)‖ ≤ M) : |r| ≤ M/a ∧ |s| ≤ 2*M/a := by
  have hz0 : 0 < z.im := ha.trans_le hz
  have him : ((r:ℂ)*z+(s:ℂ)).im = r*z.im := by simp
  have hre : ((r:ℂ)*z+(s:ℂ)).re = r*z.re+s := by simp
  have hr : |r| ≤ M/a := by
    apply (le_div_iff₀ ha).mpr
    calc
      _ ≤ |r| *z.im := mul_le_mul_of_nonneg_left hz (abs_nonneg r)
      _ = |((r:ℂ)*z+(s:ℂ)).im| := by rw [him,abs_mul,abs_of_pos hz0]
      _ ≤ _ := (Complex.abs_im_le_norm _).trans h
  refine ⟨hr,?_⟩
  have hs : |s| ≤ M+M/a := by
    calc
      _ = |(r*z.re+s)-r*z.re| := by congr 1;ring
      _ ≤ |r*z.re+s|+|r*z.re| := abs_sub _ _
      _ ≤ M+(M/a)*1 := by
        apply add_le_add
        · exact (by simpa only [hre] using (Complex.abs_re_le_norm ((r:ℂ)*z+(s:ℂ))).trans h)
        · rw [abs_mul]
          exact mul_le_mul hr hx (abs_nonneg _) (div_nonneg hM ha.le)
      _ = _ := by ring
  apply hs.trans
  apply (le_div_iff₀ ha).mpr
  have he : (M+M/a)*a=M*a+M := by field_simp
  rw [he]
  nlinarith

end DirichletWeylBound.CuspTransporterScalar
