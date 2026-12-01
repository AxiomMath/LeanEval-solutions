module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Coef

/-!
# Entries of `c E - E c` from literal tables (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {p : ℕ}

/-- Apply the operator whose columns are the table `T`. -/
@[expose] def applyTab (T : Tbl) (v : SV p) : SV p := applyC (fun n => decCol (T.getD n [])) v

/-- The table has `N` columns, indices below `N`, and represents the endomorphism `f`. -/
structure TabSem (τ : Tag) (p N : ℕ) (T : Tbl) (f : Module.End (ZMod p) (RootModule τ (ZMod p))) :
    Prop where
  len : T.length = N
  valid : ∀ col ∈ T, ∀ e ∈ col, e.1 < N
  spec : ∀ n < N, toVec τ (decCol (T.getD n []) : SV p) = f (Finsupp.single (labelAt τ n) 1)

theorem TabSem.col_valid {N : ℕ} {T : Tbl} {f} (h : TabSem τ p N T f) (n : ℕ) :
    ∀ x ∈ (decCol (T.getD n []) : SV p), x.1 < N := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  by_cases hn : n < T.length
  · rw [List.getD_eq_getElem _ _ hn] at he
    exact h.valid _ (List.getElem_mem hn) e he
  · rw [List.getD_eq_default _ _ (by omega)] at he
    simp at he

theorem TabSem.apply {N : ℕ} {T : Tbl} {f} (h : TabSem τ p N T f) (v : SV p)
    (hv : ∀ e ∈ v, e.1 < N) : toVec τ (applyTab T v) = f (toVec τ v) :=
  eval_applyC' _ _ f _ v (fun e he => h.spec e.1 (hv e he))

theorem TabSem.apply_valid {N : ℕ} {T : Tbl} {f} (h : TabSem τ p N T f) (v : SV p) :
    ∀ x ∈ applyTab T v, x.1 < N := applyC_idx _ N h.col_valid v

/-- `coef b'` of `(c E - E c) e_b`, computed from the tables. -/
@[expose] def entryV (Ct ET : Tbl) (b : ℕ) : SV p :=
  addSV (applyTab Ct (applyTab ET [(b, 1)])) (smulSV (-1) (applyTab ET (applyTab Ct [(b, 1)])))

theorem entry_spec {c E : Module.End (ZMod p) (RootModule τ (ZMod p))} {Ct ET : Tbl}
    (hc : TabSem τ p (NL τ) Ct c) (hE : TabSem τ p (NL τ) ET E) {b b' : ℕ} (hb : b < NL τ)
    (hb' : b' < NL τ) :
    (c * E - E * c) (Finsupp.single (labelAt τ b) 1) (labelAt τ b') =
      coef b' (entryV Ct ET b) := by
  have h0 : ∀ e ∈ ([(b, 1)] : SV p), e.1 < NL τ := by simpa using hb
  have h1 := hE.apply_valid [(b, 1)]
  have h2 := hc.apply_valid [(b, 1)]
  have hsingle : toVec τ ([(b, 1)] : SV p) = Finsupp.single (labelAt τ b) 1 := by
    simp [toVec_single]
  have hval : ∀ x ∈ (entryV Ct ET b : SV p), x.1 < NL τ := by
    intro x hx
    rcases addSV_idx _ _ x hx with ⟨y, hy, hy2⟩ | ⟨y, hy, hy2⟩
    · rw [← hy2]; exact hc.apply_valid _ y hy
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      rw [← hy2]; exact hE.apply_valid _ z hz
  rw [← toVec_apply τ _ hval hb']
  unfold entryV
  rw [toVec_addSV, toVec_smulSV, hc.apply _ h1, hE.apply _ h0, hE.apply _ h2, hc.apply _ h0,
    hsingle]
  simp [sub_eq_add_neg]

end CFSG.LeanEval.Ore.ExcResidue.RM
