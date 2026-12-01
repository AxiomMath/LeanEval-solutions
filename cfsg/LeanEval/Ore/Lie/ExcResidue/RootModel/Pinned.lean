module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Cols

/-!
# Executable `weylElt`, `pinnedX`, `pinnedE` (certified executable model, WP3)

Faithfulness of the sparse-vector model for the Weyl elements and for the pinned root
elements, which the corpus defines through `Classical.choose` (`pinnedData`) and witness
tables (`Tag.witnesses`).
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable (τ : Tag) {p : ℕ}

@[expose] def applyX (i : Fin τ.rank) (c : ZMod p) : SV p → SV p := applyC (xCol τ i c)
@[expose] def applyY (i : Fin τ.rank) (c : ZMod p) : SV p → SV p := applyC (yCol τ i c)
@[expose] def applyE (i : Fin τ.rank) : SV p → SV p := applyC (eCol τ i)

theorem toVec_applyX (i : Fin τ.rank) (c : ZMod p) (v : SV p) :
    toVec τ (applyX τ i c v) = xOp τ (ZMod p) i c (toVec τ v) :=
  eval_applyC _ _ (xOp τ (ZMod p) i c) _ (xCol_spec τ i c) v

theorem toVec_applyY (i : Fin τ.rank) (c : ZMod p) (v : SV p) :
    toVec τ (applyY τ i c v) = yOp τ (ZMod p) i c (toVec τ v) :=
  eval_applyC _ _ (yOp τ (ZMod p) i c) _ (yCol_spec τ i c) v

theorem toVec_applyE (i : Fin τ.rank) (v : SV p) :
    toVec τ (applyE τ i v) = infE τ (ZMod p) i (toVec τ v) :=
  eval_applyC _ _ (infE τ (ZMod p) i) _ (eCol_spec τ i) v

/-- `n_i = x_i(1) y_i(-1) x_i(1)` applied to a sparse vector. -/
@[expose] def weylApply (i : Fin τ.rank) (v : SV p) : SV p :=
  applyX τ i 1 (applyY τ i (-1) (applyX τ i 1 v))

/-- `n_i⁻¹ = x_i(-1) y_i(1) x_i(-1)` applied to a sparse vector. -/
@[expose] def weylInvApply (i : Fin τ.rank) (v : SV p) : SV p :=
  applyX τ i (-1) (applyY τ i 1 (applyX τ i (-1) v))

theorem weylElt_apply (i : Fin τ.rank) (v : SV p) :
    ((weylElt τ (ZMod p) i 1 : (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ) :
      Module.End (ZMod p) (RootModule τ (ZMod p))) (toVec τ v) = toVec τ (weylApply τ i v) := by
  simp [weylElt, weylApply, Module.End.mul_apply, toVec_applyX, toVec_applyY]

theorem weylElt_inv_apply (i : Fin τ.rank) (v : SV p) :
    (((weylElt τ (ZMod p) i 1)⁻¹ : (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ) :
      Module.End (ZMod p) (RootModule τ (ZMod p))) (toVec τ v) =
      toVec τ (weylInvApply τ i v) := by
  simp [weylElt, weylInvApply, Module.End.mul_apply, toVec_applyX, toVec_applyY]

/-- `n_{w_k} ⋯ n_{w_1}` applied to a sparse vector (the first letter acts first). -/
@[expose] def wordApply (w : List ℕ) (v : SV p) : SV p :=
  w.foldl (fun acc a => weylApply τ (τ.idx a) acc) v

/-- Its inverse `n_{w_1}⁻¹ ⋯ n_{w_k}⁻¹`. -/
@[expose] def wordInvApply (w : List ℕ) (v : SV p) : SV p :=
  w.foldr (fun a acc => weylInvApply τ (τ.idx a) acc) v

/-- The corpus' `pinnedWeyl` for a word. -/
@[expose] noncomputable def Uw (p : ℕ) (w : List ℕ) : (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ :=
  (((w.map fun i => weylElt τ (ZMod p) (τ.idx i) 1).reverse).prod)

theorem Uw_apply (w : List ℕ) (v : SV p) :
    (Uw τ p w).val (toVec τ v) =
      toVec τ (wordApply τ w v) := by
  induction w generalizing v with
  | nil => simp [Uw, wordApply]
  | cons a w ih =>
    have : Uw τ p (a :: w) = Uw τ p w * weylElt τ (ZMod p) (τ.idx a) 1 := by
      simp [Uw]
    rw [this, Units.val_mul, Module.End.mul_apply, weylElt_apply, ih]
    rfl

theorem Uw_inv_apply (w : List ℕ) (v : SV p) :
    ((Uw τ p w)⁻¹ : (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ).val (toVec τ v) =
      toVec τ (wordInvApply τ w v) := by
  induction w generalizing v with
  | nil => simp [Uw, wordInvApply]
  | cons a w ih =>
    have : Uw τ p (a :: w) = Uw τ p w * weylElt τ (ZMod p) (τ.idx a) 1 := by
      simp [Uw]
    rw [this, mul_inv_rev, Units.val_mul, Module.End.mul_apply, ih, weylElt_inv_apply]
    rfl

/-- Computable version of `pinnedData`. -/
@[expose] def pdata (α : Fin τ.rank → ℤ) : Fin τ.rank × List ℕ × ℤ :=
  match (List.finRange τ.rank).find? (fun j => decide (α = Pi.single j 1)) with
  | some j => (j, [], 1)
  | none =>
    match (List.finRange τ.rank).find? (fun j => decide (α = -Pi.single j 1)) with
    | some j => (j, [(j : ℕ)], -1)
    | none =>
      let k := τ.witnesses.roots.findIdx fun c => decide (decodeVec (τ := τ) c = α)
      (τ.idx (τ.witnesses.seeds.getD k 0), decodeWord (τ.witnesses.words.getD k 0), 1)

theorem single_inj {i j : Fin τ.rank} (h : (Pi.single i 1 : Fin τ.rank → ℤ) = Pi.single j 1) :
    i = j := by
  by_contra hij
  have := congrFun h i
  simp [Pi.single_apply, hij] at this

theorem pinnedData_eq (α : Fin τ.rank → ℤ) : pinnedData τ α = pdata τ α := by
  unfold pinnedData pdata
  by_cases h : ∃ j, α = Pi.single j 1
  · rw [dif_pos h]
    cases hf : (List.finRange τ.rank).find? (fun j => decide (α = Pi.single j 1)) with
    | none =>
      obtain ⟨j, hj⟩ := h
      have := List.find?_eq_none.1 hf j (List.mem_finRange j)
      simp [hj] at this
    | some j =>
      have h1 := List.find?_some hf
      simp only [decide_eq_true_eq] at h1
      have := single_inj τ (h.choose_spec.symm.trans h1)
      simp [this]
  · rw [dif_neg h]
    have hf : (List.finRange τ.rank).find? (fun j => decide (α = Pi.single j 1)) = none := by
      rw [List.find?_eq_none]
      intro j _ hd
      exact h ⟨j, by simpa using hd⟩
    rw [hf]
    by_cases h' : ∃ j, α = -Pi.single j 1
    · rw [dif_pos h']
      cases hf' : (List.finRange τ.rank).find? (fun j => decide (α = -Pi.single j 1)) with
      | none =>
        obtain ⟨j, hj⟩ := h'
        have := List.find?_eq_none.1 hf' j (List.mem_finRange j)
        simp [hj] at this
      | some j =>
        have h1 := List.find?_some hf'
        simp only [decide_eq_true_eq] at h1
        have := single_inj τ (neg_injective ((h'.choose_spec.symm.trans h1)))
        simp [this]
    · rw [dif_neg h']
      have hf' : (List.finRange τ.rank).find? (fun j => decide (α = -Pi.single j 1)) = none := by
        rw [List.find?_eq_none]
        intro j _ hd
        exact h' ⟨j, by simpa using hd⟩
      rw [hf']

/-- `pinnedX α c` applied to a sparse vector. -/
@[expose] def pinX (α : Fin τ.rank → ℤ) (c : ZMod p) (v : SV p) : SV p :=
  wordApply τ (pdata τ α).2.1 (applyX τ (pdata τ α).1 (((pdata τ α).2.2 : ZMod p) * c)
    (wordInvApply τ (pdata τ α).2.1 v))

/-- `pinnedE α` applied to a sparse vector. -/
@[expose] def pinE (α : Fin τ.rank → ℤ) (v : SV p) : SV p :=
  smulSV ((pdata τ α).2.2 : ZMod p) (wordApply τ (pdata τ α).2.1
    (applyE τ (pdata τ α).1 (wordInvApply τ (pdata τ α).2.1 v)))

theorem pinnedX_apply (α : Fin τ.rank → ℤ) (c : ZMod p) (v : SV p) :
    (pinnedX τ (ZMod p) α c).val (toVec τ v) = toVec τ (pinX τ α c v) := by
  have h : pinnedX τ (ZMod p) α c = Uw τ p (pinnedData τ α).2.1 *
      xUnit τ (ZMod p) (pinnedData τ α).1 ((pinnedData τ α).2.2 • c) * (Uw τ p (pinnedData τ α).2.1)⁻¹ := rfl
  rw [h, Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply,
    Uw_inv_apply, pinnedData_eq]
  show (Uw τ p _).val ((xOp τ (ZMod p) _ _) _) = _
  rw [← toVec_applyX, Uw_apply]
  simp [pinX, zsmul_eq_mul]

theorem pinnedE_apply (α : Fin τ.rank → ℤ) (v : SV p) :
    pinnedE τ (ZMod p) α (toVec τ v) = toVec τ (pinE τ α v) := by
  have h : pinnedE τ (ZMod p) α = ((pinnedData τ α).2.2 : ZMod p) •
      ((Uw τ p (pinnedData τ α).2.1).val * infE τ (ZMod p) (pinnedData τ α).1 *
        ((Uw τ p (pinnedData τ α).2.1)⁻¹).val) := rfl
  rw [h, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, Uw_inv_apply,
    pinnedData_eq, ← toVec_applyE, Uw_apply, pinE, toVec_smulSV]

theorem xUnit_apply (i : Fin τ.rank) (c : ZMod p) (v : SV p) :
    (xUnit τ (ZMod p) i c).val (toVec τ v) = toVec τ (applyX τ i c v) := (toVec_applyX τ i c v).symm

theorem yUnit_apply (i : Fin τ.rank) (c : ZMod p) (v : SV p) :
    (yUnit τ (ZMod p) i c).val (toVec τ v) = toVec τ (applyY τ i c v) := (toVec_applyY τ i c v).symm

end CFSG.LeanEval.Ore.ExcResidue.RM
