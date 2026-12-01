module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Parts

/-!
# Executable `pinnedX` with literal tables (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {p : ℕ} (O : FOps τ p)

/-- `pinnedX α c` applied to a sparse vector, with `d = pinnedData τ α` given. -/
@[expose] def FOps.pinXd (d : Fin τ.rank × List ℕ × ℤ) (c : ZMod p) (v : SV p) : SV p :=
  O.word d.2.1 (O.X d.1 ((d.2.2 : ZMod p) * c) (O.wordInv d.2.1 v))

theorem FOps.pinXd_apply (α : Fin τ.rank → ℤ) (d : Fin τ.rank × List ℕ × ℤ)
    (hd : pinnedData τ α = d) (c : ZMod p) (v : SV p) :
    (pinnedX τ (ZMod p) α c).val (toVec τ v) = toVec τ (O.pinXd d c v) := by
  have h : pinnedX τ (ZMod p) α c = Uw τ p (pinnedData τ α).2.1 *
      xUnit τ (ZMod p) (pinnedData τ α).1 ((pinnedData τ α).2.2 • c) *
        (Uw τ p (pinnedData τ α).2.1)⁻¹ := rfl
  rw [h, hd, Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply,
    O.Uw_inv_apply]
  show (Uw τ p _).val ((xOp τ (ZMod p) _ _) _) = _
  rw [← O.hX, O.Uw_apply]
  simp [FOps.pinXd, zsmul_eq_mul]

theorem pinnedX_zero (α : Fin τ.rank → ℤ) : pinnedX τ (ZMod p) α 0 = 1 := by
  unfold pinnedX
  have : xUnit τ (ZMod p) (pinnedData τ α).1 ((pinnedData τ α).2.2 • (0 : ZMod p)) = 1 := by
    refine Units.ext ?_
    simp [xUnit, xOp_zero]
  rw [this]; simp

/-- Table lookup for `x_α(1)` and `x_α(2)`, falling back to the proven path. -/
@[expose] def FOps.pxOp (T1 T2 : Tbl) (d : Fin τ.rank × List ℕ × ℤ) (c : ZMod p) (v : SV p) :
    SV p :=
  if c = 0 then v
  else if c = 1 then applyC (tabCol T1 (fun n => O.pinXd d 1 [(n, 1)])) v
  else if c = 2 then applyC (tabCol T2 (fun n => O.pinXd d 2 [(n, 1)])) v
  else O.pinXd d c v

theorem FOps.pxOp_apply {N : ℕ} (T1 T2 : Tbl) (α : Fin τ.rank → ℤ)
    (d : Fin τ.rank × List ℕ × ℤ) (hd : pinnedData τ α = d)
    (h1 : chkTab N T1 (fun n => O.pinXd d 1 [(n, 1)]) = true)
    (h2 : chkTab N T2 (fun n => O.pinXd d 2 [(n, 1)]) = true) (c : ZMod p) (v : SV p) :
    toVec τ (O.pxOp T1 T2 d c v) = (pinnedX τ (ZMod p) α c).val (toVec τ v) := by
  have hcol : ∀ (T : Tbl) (cc : ZMod p), chkTab N T (fun n => O.pinXd d cc [(n, 1)]) = true →
      toVec τ (applyC (tabCol T (fun n => O.pinXd d cc [(n, 1)])) v) =
        (pinnedX τ (ZMod p) α cc).val (toVec τ v) := by
    intro T cc h
    refine eval_applyC _ _ ((pinnedX τ (ZMod p) α cc).val) _ (fun n => ?_) v
    show toVec τ (tabCol T _ n) = _
    rw [tabCol_spec _ _ N h, ← toVec_single_one, O.pinXd_apply α d hd]
  unfold FOps.pxOp
  by_cases h0 : c = 0
  · subst h0; simp [pinnedX_zero]
  · by_cases h3 : c = 1
    · subst h3; simp only [if_neg h0, if_true]; exact hcol T1 1 h1
    · by_cases h4 : c = 2
      · subst h4; simp only [if_neg h0, if_neg h3, if_true]; exact hcol T2 2 h2
      · simp only [if_neg h0, if_neg h3, if_neg h4]
        exact (O.pinXd_apply α d hd c v).symm

end CFSG.LeanEval.Ore.ExcResidue.RM
