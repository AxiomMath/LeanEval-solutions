module

public import LeanEval.Ore.Sporadic.ONan.K.Dat

/-!
# O'Nan, class certificate of `L3(7):2`: from the checks to the embedding
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.ONK

open CFSG.Sporadic.ON CFSG.Sporadic.ON.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
open Equiv

variable {P : Pre}

theorem xs_lt (h : P.ptsOK = true) {i : ℕ} (hi : i < P.n) : P.xs i < nPts := by
  unfold Pre.ptsOK at h
  simpa using (List.all_eq_true.1 h) i (List.mem_range.2 hi)

/-- the embedding of the points into the lines -/
@[expose] noncomputable def emb (h : P.ptsOK = true) (i : Fin P.n) : Fin nLines :=
  lineF ⟨P.xs i.val, xs_lt h i.isLt⟩

theorem emb_val (h : P.ptsOK = true) (i : Fin P.n) : (emb h i).val = lv (P.xs i.val) :=
  lineF_val _

theorem emb_inj (h : P.ptsOK = true) (hi : P.injOK = true) : Function.Injective (emb h) := by
  intro i j hij
  have hv : lv (P.xs i.val) = lv (P.xs j.val) := by
    rw [← emb_val h, ← emb_val h, hij]
  have := (injAux_sound P P.n 0 0 hi).2 i.val i.isLt j.val j.isLt (by simpa using hv)
  exact Fin.ext this

theorem gw_smul_fin (w : List ℕ) (k : Fin nPts) :
    gw w • k = ⟨wap w k.val, (idx_gw w k.isLt).2⟩ := by
  apply Fin.ext
  have := (idx_gw w k.isLt).1
  rw [idx_of_lt _ k.isLt] at this
  exact this

theorem gw_smul_emb (h : P.ptsOK = true) (w : List ℕ) (i : Fin P.n) :
    gw w • emb h i = lineF ⟨wap w (P.xs i.val), (idx_gw w (xs_lt h i.isLt)).2⟩ := by
  unfold emb
  exact (lineF_smul (gw w) _).symm.trans (congrArg lineF (gw_smul_fin w _))

theorem act_emb (h : P.ptsOK = true) (w : List ℕ) (T : ℕ) (hT : P.tabOK T = true)
    (hact : P.actOK w T = true) (i : Fin P.n) (hj : rd 13 T i.val < P.n) :
    gw w • emb h i = emb h ⟨rd 13 T i.val, hj⟩ := by
  rw [gw_smul_emb]
  apply Fin.ext
  rw [lineF_val, emb_val]
  unfold Pre.actOK at hact
  simpa using (List.all_eq_true.1 hact) i.val (List.mem_range.2 i.isLt)

theorem tab_lt (T : ℕ) (hT : P.tabOK T = true) {i : ℕ} (hi : i < P.n) : rd 13 T i < P.n := by
  unfold Pre.tabOK at hT
  simpa using (List.all_eq_true.1 hT) i (List.mem_range.2 hi)

theorem gw_stab (w : List ℕ) (hr : rootOK w = true) :
    gw w ∈ MulAction.stabilizer J line0 := by
  rw [MulAction.mem_stabilizer_iff, ← lineF_root]
  refine (lineF_smul (gw w) root).symm.trans ?_
  apply Fin.ext
  have e := congrArg Fin.val (congrArg lineF (gw_smul_fin w root))
  refine e.trans ?_
  rw [lineF_val, lineF_val]
  unfold rootOK at hr
  simpa using hr

/-- the permutation of the points induced by a word -/
theorem perm_of_act (h : P.ptsOK = true) (hi : P.injOK = true) (w : List ℕ) (T : ℕ)
    (hT : P.tabOK T = true) (hact : P.actOK w T = true) :
    ∃ σ : Perm (Fin P.n), (∀ i, (σ i).val = rd 13 T i.val) ∧
      ∀ i, gw w • emb h i = emb h (σ i) := by
  let f : Fin P.n → Fin P.n := fun i => ⟨rd 13 T i.val, tab_lt T hT i.isLt⟩
  have hf : Function.Injective f := by
    intro i j hij
    have e1 := act_emb h w T hT hact i (tab_lt T hT i.isLt)
    have e2 := act_emb h w T hT hact j (tab_lt T hT j.isLt)
    have : gw w • emb h i = gw w • emb h j := by
      rw [e1, e2]; exact congrArg (emb h) hij
    exact emb_inj h hi (smul_left_cancel _ this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i => rfl, fun i => ?_⟩
  exact act_emb h w T hT hact i (tab_lt T hT i.isLt)

end CFSG.LeanEval.Ore.ONK
