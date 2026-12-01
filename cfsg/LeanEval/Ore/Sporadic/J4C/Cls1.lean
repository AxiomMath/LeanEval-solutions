module

public import LeanEval.Ore.Sporadic.J4C.Final2
public import LeanEval.Ore.Sporadic.J4C.ClsData

/-!
# J4-3A: normal forms and the per-class checks
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.J4

/-! ### normal forms -/

@[expose] def NV (c : Nat × Nat × Nat) : Prop := c.1 < 1980 ∧ c.2.1 < 336 ∧ c.2.2 < 4

instance (c : Nat × Nat × Nat) : Decidable (NV c) := by unfold NV; infer_instance

@[expose] noncomputable def nfPerm (c : Nat × Nat × Nat) : Perm (Fin 1980) :=
  tauJ 0 c.1 * tauJ 1 c.2.1 * tauJ 2 c.2.2

@[expose] def nfEv (c : Nat × Nat × Nat) (p : Nat) : Nat := nodeF 0 c.1 (nodeF 1 c.2.1 (nodeF 2 c.2.2 p))

@[expose] def nfEvI (c : Nat × Nat × Nat) (p : Nat) : Nat :=
  tdat.tinv 2 c.2.2 (tdat.tinv 1 c.2.1 (tdat.tinv 0 c.1 p))

theorem cnt_vals : cntN 0 = 1980 ∧ cntN 1 = 336 ∧ cntN 2 = 4 := cntN_vals

theorem nfPerm_mem {c : Nat × Nat × Nat} (h : NV c) : nfPerm c ∈ Gp := by
  obtain ⟨h0, h1, h2⟩ := cnt_vals
  have a := (tau_facts (i := 0) (k := c.1) (by norm_num) (by rw [h0]; exact h.1)).1
  have b := (tau_facts (i := 1) (k := c.2.1) (by norm_num) (by rw [h1]; exact h.2.1)).1
  have d := (tau_facts (i := 2) (k := c.2.2) (by norm_num) (by rw [h2]; exact h.2.2)).1
  exact Gp.mul_mem (Gp.mul_mem a b) d

theorem app_nfPerm {c : Nat × Nat × Nat} (h : NV c) {p : Nat} (hp : p < 1980) :
    app (nfPerm c) p = nfEv c p := by
  obtain ⟨h0, h1, h2⟩ := cnt_vals
  have e2 := nodeF_pr (i := 2) (k := c.2.2) (by norm_num) (by rw [h2]; exact h.2.2)
  have e1 := nodeF_pr (i := 1) (k := c.2.1) (by norm_num) (by rw [h1]; exact h.2.1)
  have e0 := nodeF_pr (i := 0) (k := c.1) (by norm_num) (by rw [h0]; exact h.1)
  unfold nfPerm nfEv
  rw [app_mul, app_mul, ← e2 p hp, ← e1 _ (by rw [e2 p hp]; exact app_lt _ hp),
    ← e0 _ (by rw [e1 _ (by rw [e2 p hp]; exact app_lt _ hp), e2 p hp]; exact app_lt _ (app_lt _ hp))]

theorem app_nfPerm_inv {c : Nat × Nat × Nat} (h : NV c) {p : Nat} (hp : p < 1980) :
    app (nfPerm c)⁻¹ p = nfEvI c p := by
  obtain ⟨h0, h1, h2⟩ := cnt_vals
  have e2 := (tau_facts (i := 2) (k := c.2.2) (by norm_num) (by rw [h2]; exact h.2.2)).2.2
  have e1 := (tau_facts (i := 1) (k := c.2.1) (by norm_num) (by rw [h1]; exact h.2.1)).2.2
  have e0 := (tau_facts (i := 0) (k := c.1) (by norm_num) (by rw [h0]; exact h.1)).2.2
  unfold nfPerm nfEvI
  rw [mul_inv_rev, mul_inv_rev, app_mul, app_mul, ← e0 p hp,
    ← e1 _ (by rw [e0 p hp]; exact app_lt _ hp),
    ← e2 _ (by rw [e1 _ (by rw [e0 p hp]; exact app_lt _ hp), e0 p hp]; exact app_lt _ (app_lt _ hp))]

theorem perm_eq_of_base {x y : Perm (Fin 1980)} (hx : x ∈ Gp) (hy : y ∈ Gp)
    (h : ∀ j < 3, app x j = app y j) : x = y := by
  have : x⁻¹ * y = 1 := chainJ.2 _ (Gp.mul_mem (Gp.inv_mem hx) hy) (fun j hj => by
    rw [app_mul, ← h j hj, app_inv_app])
  exact inv_mul_eq_one.1 this

end CFSG.LeanEval.Ore.J4C
