module
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.EReal.Inv
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Algebra

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NearMellinInterpolation

/-- Elementary interpolation keeps both the AFE size saving and five powers of decay. -/
lemma bound {x w b p u v m : ℝ} (hx : 0≤x) (hw : 0≤w) (hb : 0≤b)
    (hp : 0≤p) (hu : 0≤u) (hv : 0≤v) (hm : 0≤m)
    (h0 : x≤u*m*p) (h10 : w^10*x≤v*m*b^10) :
    w^5*x≤(u+v+1)*m*b^5*Real.sqrt p := by
  have hprod := mul_le_mul h0 h10 (mul_nonneg (pow_nonneg hw _) hx) (mul_nonneg (mul_nonneg hu hm) hp)
  have huv : u*v≤(u+v+1)^2 := by nlinarith [sq_nonneg u,sq_nonneg v,mul_nonneg hu hv]
  have hs : (w^5*x)^2≤((u+v+1)*m*b^5*Real.sqrt p)^2 := by
    calc
      _ ≤ (u*v)*(m^2*b^10*p) := by nlinarith only [hprod]
      _ ≤ (u+v+1)^2*(m^2*b^10*p) := mul_le_mul_of_nonneg_right huv (by positivity)
      _ = _ := by rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hp];ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hs

end DirichletWeylBound.NearMellinInterpolation
