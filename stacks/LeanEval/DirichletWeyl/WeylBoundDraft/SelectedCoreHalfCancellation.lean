module
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.ENatToNat

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.SelectedCoreHalfCancellation
open Real

/-- The exact scalar cancellation behind the conductor-uniform selected main term. -/
lemma scalar {q X L H a P : ℝ} (hq : 0<q) (hX : 0<X) (hL : 0<L) (ha : 0≤a)
    (hH : H=X*(q*L)) (hP : P=a*q*X*L^2) :
    H/(q^3*L^2)*Real.sqrt P*X^(-3/2:ℝ)*q^(3/2:ℝ)=Real.sqrt a := by
  have hqhalf : q^(3/2:ℝ)=q*Real.sqrt q := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hq,Real.rpow_one,←Real.sqrt_eq_rpow]
  have hXhalf : X^(-3/2:ℝ)=(X*Real.sqrt X)⁻¹ := by
    rw [show (-3/2:ℝ)=-(1+1/2) by norm_num,Real.rpow_neg hX.le,
      Real.rpow_add hX,Real.rpow_one,←Real.sqrt_eq_rpow]
  have hroot : Real.sqrt P=Real.sqrt a*Real.sqrt q*Real.sqrt X*L := by
    rw [hP,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_mul ha,Real.sqrt_sq_eq_abs,abs_of_pos hL]
  rw [hH,hroot,hqhalf,hXhalf]
  field_simp [hq.ne',hL.ne',hX.ne',(Real.sqrt_pos.mpr hX).ne']
  linear_combination Real.sqrt a*(Real.sq_sqrt hq.le)

lemma product_half (L : Fin 4 → ℝ) (hL : ∀i,0<L i) :
    (∏i,L i^(1/2:ℝ))=Real.sqrt (∏i,L i) := by
  rw [Real.sqrt_eq_rpow,Real.finsetProd_rpow Finset.univ L (fun i _=>(hL i).le)]

lemma product_shift (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (η : ℝ) :
    (∏i,L i^(1/2+η))=Real.sqrt (∏i,L i)*(∏i,L i)^η := by
  simp_rw [Real.rpow_add (hL _)]
  rw [Finset.prod_mul_distrib,product_half L hL,Real.finsetProd_rpow Finset.univ L (fun i _=>(hL i).le)]

end DirichletWeylBound.SelectedCoreHalfCancellation
