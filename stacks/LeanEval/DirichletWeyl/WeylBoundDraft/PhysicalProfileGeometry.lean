module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.PhysicalProfileGeometry

/-- Exact physical support factors for a dyadic modulus. -/
lemma ratio_bounds {S C r : ℝ} (hS : 0≤S) (hC : 0<C)
    (hl : C/2≤r) (hu : r≤2*C) : S/C/2≤S/r ∧ S/r≤2*(S/C) := by
  have hr : 0<r := lt_of_lt_of_le (by positivity : 0<C/2) hl
  constructor
  · calc
      S/C/2=S/(2*C) := by ring
      _ ≤ S/r := div_le_div_of_nonneg_left hS hr hu
  · calc
      S/r≤S/(C/2) := div_le_div_of_nonneg_left hS (by positivity) hl
      _ =2*(S/C) := by ring

lemma smallU {T X x : ℝ} (hcenter : 2*T^2≤X) (hl : X/2≤x) : T^2≤x := by
  linarith

lemma transition {T E X x : ℝ} (hE : 0<E) (hcenter : T^2/(2*E)≤X) (hl : X/2≤x) :
    T^2≤(4*E)*x := by
  have hh := (div_le_iff₀ (by positivity : 0<2*E)).mp hcenter
  nlinarith

lemma largeU {T E X x : ℝ} (hE : 0<E) (hcenter : X<T^2/(2*E)) (hu : x≤2*X) :
    E*x<T^2 := by
  have hh := (lt_div_iff₀ (by positivity : 0<2*E)).mp hcenter
  nlinarith

end DirichletWeylBound.PhysicalProfileGeometry
