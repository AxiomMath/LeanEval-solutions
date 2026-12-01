module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.RingTheory.Int.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.Gamma0UnitLift

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

/-- Every residue unit is the actual lower-right entry of an integral Gamma0 matrix. -/
theorem exists_lift (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    ∃ γ : Gamma0 q, Gamma0Map q γ = (u : ZMod q) := by
  have hc : (u.val.val).Coprime q :=
    (ZMod.isUnit_iff_coprime u.val.val q).mp (by simp)
  have hi : IsCoprime (q : ℤ) (u.val.val : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using hc.symm
  obtain ⟨g, hg0, hg1⟩ := hi.exists_SL2_row 1
  have hg : g ∈ Gamma0 q := by
    rw [Gamma0_mem, hg0]
    simp
  refine ⟨⟨g, hg⟩, ?_⟩
  change (g 1 1 : ZMod q) = _
  rw [hg1]
  simp

end DirichletWeylBound.Gamma0UnitLift
