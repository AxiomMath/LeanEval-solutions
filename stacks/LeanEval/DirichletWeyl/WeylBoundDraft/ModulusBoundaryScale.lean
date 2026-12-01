module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ModulusBoundaryScale
open Real

lemma lower {q Q L : ℝ}{r : ℕ}(hq : 0<q)(hQ : 0≤Q)
    (hr : ⌊Q^L/q⌋₊<r) : Q^L<q*r := by
  have h := (Nat.floor_lt (div_nonneg (Real.rpow_nonneg hQ L) hq.le)).mp hr
  exact (div_lt_iff₀ hq).mp h |>.trans_eq (by ring)

/-- Exact broad support from a natural floor cutoff; two extra Q powers absorb the factor4. -/
lemma upper {q Q L : ℝ}{r : ℕ}(hq : 0<q)(hQ : 2≤Q)(hqL : q≤Q^L)
    (hr : r≤2*(⌊Q^L/q⌋₊+1)) : q*r≤Q^(L+2) := by
  have hfloor : (⌊Q^L/q⌋₊:ℝ)≤Q^L/q :=
    Nat.floor_le (div_nonneg (Real.rpow_nonneg (by linarith : 0≤Q) L) hq.le)
  have hf : q*(⌊Q^L/q⌋₊:ℝ)≤Q^L := by
    have h := (le_div_iff₀ hq).mp hfloor
    nlinarith
  have hr' : (r:ℝ)≤2*((⌊Q^L/q⌋₊:ℝ)+1) := by exact_mod_cast hr
  calc
    q*r≤4*Q^L := by nlinarith
    _ = Q^L*4 := by ring
    _ ≤ Q^L*Q^2 := by gcongr;nlinarith
    _ = Q^(L+2) := by rw [Real.rpow_add (by linarith),Real.rpow_two]

end DirichletWeylBound.ModulusBoundaryScale
