module

public import LeanEval.Ore.Sporadic.B3B.NineW

/-!
# 9-layer: certificates that a normal form is `GoodP`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

theorem Om_expl (v w : V) :
    Om v w = v 0 * w 4 + 2 * (v 4 * w 0) + (v 1 * w 5 + 2 * (v 5 * w 1)) + (v 2 * w 6 + 2 * (v 6 * w 2)) +
      (v 3 * w 7 + 2 * (v 7 * w 3)) := by
  simp only [Om, frm, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  simp [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `Om` on digit lists -/
@[expose] def omC (a b : Vl) : Nat :=
  a.getD 0 0 * b.getD 4 0 + 2 * (a.getD 4 0 * b.getD 0 0) + (a.getD 1 0 * b.getD 5 0 + 2 * (a.getD 5 0 * b.getD 1 0)) +
    (a.getD 2 0 * b.getD 6 0 + 2 * (a.getD 6 0 * b.getD 2 0)) +
    (a.getD 3 0 * b.getD 7 0 + 2 * (a.getD 7 0 * b.getD 3 0))

theorem Om_toVec (a b : Vl) : Om (toVec a) (toVec b) = ((omC a b : ℕ) : ZMod 3) := by
  rw [Om_expl]; simp [toVec, omC]

/-- `kappa ⟨r, s⟩` on digit lists -/
@[expose] def kappaC (sD : Dg) (r : Vl) : Nat :=
  (2 * omC r (mv sD r) + 2 * omC (vadd r (mv sD r)) (mv sD (mv sD r))) % 3

theorem kappa_toVec {s : S} {sD : Dg} (hs : RepS sD s) {r : Vl} (hr : WFv r) :
    kappa (modOf r s) = ((kappaC sD r : ℕ) : ZMod 3) := by
  have h1 := mv_sound hs.1 hr
  have h2 := mv_sound hs.1 h1.1
  have h3 := vadd_sound hr h1.1
  show kappa ⟨toVec r, s⟩ = _
  rw [kappa_eq, act_toVec hs hr, act_toVec hs h1.1, ← h3.2, Om_toVec, Om_toVec]
  simp [kappaC, ZMod.natCast_mod]

/-- a certificate for `GoodP` -/
inductive GCert where
  | kap : GCert
  | cov (j : Nat) (x : Vl) : GCert
  | wd (wi : Nat) (inv : Bool) (w : List Nat) (x : Vl) : GCert

@[expose] def goodC (sD BD : Dg) (r : Vl) : GCert → Bool
  | .kap => kappaC sD r == 0
  | .cov j x =>
    match JT[j]? with
    | none => false
    | some e =>
      decide (WFv x) &&
      (mulD (mulD sD (packRows BD)) (packRows e.1) == mulD e.1 (packRows (mulD sD (packRows BD)))) &&
      (vadd r (mv (mulD sD (packRows BD)) (vsub x (mv e.1 x))) == vadd (vsub x (mv e.1 x)) (mv e.1 r))
  | .wd wi inv w x =>
    match WT[wi]? with
    | none => false
    | some e =>
      decide (WFv x) &&
      (if inv then
        (mulD (mulD e.2.2 (packRows (evalW idD w))) (packRows (mulD sD (packRows BD))) == evalW idD w) &&
        (vadd (vadd e.1 (mv e.2.2 x)) (mv (mulD e.2.2 (packRows (evalW idD w))) r) == x)
      else
        (mulD (evalW idD w) (packRows (mulD sD (packRows BD))) == mulD e.2.2 (packRows (evalW idD w))) &&
        (vadd x (mv (evalW idD w) r) == vadd e.1 (mv e.2.2 x)))

theorem WT_get {wi : Nat} {e : Vl × List Nat × Dg} (he : WT[wi]? = some e) :
    WFv e.1 ∧ RepS e.2.2 (wordS e.2.1) ∧ modOf e.1 (wordS e.2.1) ∈ Wset := by
  have hmem : e ∈ WT := List.mem_of_getElem? he
  have := (List.all_eq_true.1 WT_ok) e hmem
  simp only [wOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  refine ⟨this.1, ?_, e, hmem, rfl⟩
  rw [← this.2]; exact RepS_word _

theorem conj_modOf (x : Vl) (M : S) (J : S) (hJ : J = M * j0bar * M⁻¹) :
    modOf x M * j0 * (modOf x M)⁻¹ = ⟨toVec x - act J (toVec x), J⟩ := by
  have hm : modOf x M = Mod.tr (toVec x) * Mod.emb M := by
    apply Mod.ext' <;> simp [modOf, Mod.tr, Mod.emb, Mod.mul_def, act_zero]
  rw [hm, mul_inv_rev, show Mod.tr (toVec x) * Mod.emb M * j0 * ((Mod.emb M)⁻¹ * (Mod.tr (toVec x))⁻¹) =
      Mod.tr (toVec x) * (Mod.emb M * j0 * (Mod.emb M)⁻¹) * (Mod.tr (toVec x))⁻¹ by simp only [mul_assoc]]
  have hj0 : j0 = ⟨0, j0bar⟩ := rfl
  rw [hj0, Mod.conj_emb, act_zero, Mod.conj_tr, ← hJ, zero_add]

end CFSG.LeanEval.Ore.B3B
