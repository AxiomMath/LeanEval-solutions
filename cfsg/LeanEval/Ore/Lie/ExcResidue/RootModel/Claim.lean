module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.PXOp

/-!
# Witness verification for "some conjugate lowers the level" (certified executable model, WP3)

`verifyW` checks, with literal tables, that entry `(b', b)` of `Y U Y⁻¹` is nonzero with
`weight b' < weight b + m`, for `U` a product of `pinnedX` factors and `Y = y_i(w)`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {p : ℕ}

/-- Computable height. -/
@[expose] def htC (β : Fin τ.rank → ℤ) : ℤ := ((List.finRange τ.rank).map β).sum

theorem height_eq_htC (β : Fin τ.rank → ℤ) : height β = htC β := by
  simp [height, htC, Fin.sum_univ_def]

/-- Weight of label number `n`. -/
@[expose] def Hc (τ : Tag) (n : ℕ) : ℤ :=
  match kind τ n with
  | .inl _ => 0
  | .inr β => htC β

theorem weight_labelAt (n : ℕ) : Label.weight (labelAt τ n) = Hc τ n := by
  unfold Hc
  rcases hk : kind τ n with j | β
  · obtain ⟨-, hl⟩ := kind_inl τ hk
    rw [hl]; rfl
  · obtain ⟨hr, hl⟩ := kind_inr τ hk
    rw [hl]; exact height_eq_htC β

/-- Literal data of the `pinnedX` factors. -/
structure PXData (τ : Tag) where
  codes : List ℕ
  pd : List (Fin τ.rank × List ℕ × ℤ)
  T1 : List Tbl
  T2 : List Tbl

variable (O : FOps τ p) (PX : PXData τ)

@[expose] def pxDflt (τ : Tag) : Fin τ.rank × List ℕ × ℤ := (τ.idx 0, [], 1)

@[expose] def PXData.alpha (g : ℕ) : Fin τ.rank → ℤ := decodeVec (τ := τ) (PX.codes.getD g 0)

/-- The tables of `PX` are correct (up to `N` columns). -/
@[expose] def PXData.ok (N : ℕ) : Prop :=
  ∀ g < PX.codes.length,
    pinnedData τ (PX.alpha g) = PX.pd.getD g (pxDflt τ) ∧
    chkTab N (PX.T1.getD g []) (fun n => O.pinXd (PX.pd.getD g (pxDflt τ)) (1 : ZMod p) [(n, 1)]) = true ∧
    chkTab N (PX.T2.getD g []) (fun n => O.pinXd (PX.pd.getD g (pxDflt τ)) (2 : ZMod p) [(n, 1)]) = true

/-- `∏ x_{γ_j}(c_j)` (factor `j` is the global root `idxs[j]`) applied to a sparse vector. -/
@[expose] def applyU (idxs : List ℕ) (cs : List (ZMod p)) (v : SV p) : SV p :=
  (idxs.zip cs).foldr (fun gc acc =>
    O.pxOp (PX.T1.getD gc.1 []) (PX.T2.getD gc.1 []) (PX.pd.getD gc.1 (pxDflt τ)) gc.2 acc) v

/-- The group element `∏ x_{γ_j}(c_j)`. -/
@[expose] noncomputable def Uprod (roots : List (Fin τ.rank → ℤ)) (cs : List (ZMod p)) :
    (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ :=
  (List.zipWith (fun γ c => pinnedX τ (ZMod p) γ c) roots cs).prod

theorem applyU_apply {N : ℕ} (hPX : PX.ok O N) (idxs : List ℕ) (hg : ∀ g ∈ idxs, g < PX.codes.length)
    (cs : List (ZMod p)) (v : SV p) :
    (Uprod (idxs.map PX.alpha) cs).val (toVec τ v) = toVec τ (applyU O PX idxs cs v) := by
  induction idxs generalizing cs with
  | nil => simp [Uprod, applyU]
  | cons g idxs ih =>
    cases cs with
    | nil => simp [Uprod, applyU]
    | cons c cs =>
      have hg' := hg g List.mem_cons_self
      obtain ⟨hd, h1, h2⟩ := hPX g hg'
      have : Uprod ((g :: idxs).map PX.alpha) (c :: cs) =
          pinnedX τ (ZMod p) (PX.alpha g) c * Uprod (idxs.map PX.alpha) cs := by
        simp [Uprod]
      rw [this, Units.val_mul, Module.End.mul_apply,
        ih (fun g' hg'' => hg g' (List.mem_cons_of_mem _ hg'')) cs]
      show _ = toVec τ (O.pxOp _ _ _ _ _)
      rw [O.pxOp_apply _ _ (PX.alpha g) _ hd h1 h2]
      rfl

/-- Verification of one witness `(i, w, b, b')` for the tuple `cs` at level `m`. -/
@[expose] def verifyW (N m : ℕ) (idxs : List ℕ) (cs : List (ZMod p)) (wit : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let i := wit.1
  let wc : ZMod p := ((wit.2.1 : ℕ) : ZMod p)
  let b := wit.2.2.1
  let b' := wit.2.2.2
  let v3 := O.Y (τ.idx i) wc (applyU O PX idxs cs (O.Y (τ.idx i) (-wc) [(b, 1)]))
  decide (b < N) && decide (b' < N) && decide (b ≠ b') && decide (wc ≠ 0) &&
    v3.all (fun e => decide (e.1 < N)) && decide (Hc τ b' < Hc τ b + m) &&
    decide (coef b' v3 ≠ 0)

theorem verifyW_sound {N m : ℕ} (hN : N = NL τ) (hPX : PX.ok O N) (idxs : List ℕ)
    (hg : ∀ g ∈ idxs, g < PX.codes.length) (cs : List (ZMod p)) (wit : ℕ × ℕ × ℕ × ℕ)
    (h : verifyW O PX N m idxs cs wit = true) :
    ∃ i : Fin τ.rank, ∃ w : ZMod p, w ≠ 0 ∧ ∃ a b : Label τ, a ≠ b ∧
      Label.weight a < Label.weight b + (m : ℤ) ∧
      ((yUnit τ (ZMod p) i w * Uprod (idxs.map PX.alpha) cs * (yUnit τ (ZMod p) i w)⁻¹ :
        (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ) : Module.End (ZMod p) (RootModule τ (ZMod p)))
        (Finsupp.single b 1) a ≠ 0 := by
  classical
  obtain ⟨i, w0, b, b'⟩ := wit
  simp only [verifyW, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hb'⟩, hne⟩, hw⟩, hv⟩, hgap⟩, hcoef⟩ := h
  set wc : ZMod p := ((w0 : ℕ) : ZMod p) with hwc
  refine ⟨τ.idx i, wc, hw, labelAt τ b', labelAt τ b, ?_, ?_, ?_⟩
  · exact fun h => hne (labelAt_inj τ (hN ▸ hb') (hN ▸ hb) h).symm
  · rw [weight_labelAt, weight_labelAt]; exact hgap
  · set v0 : SV p := [(b, 1)]
    set v1 := O.Y (τ.idx i) (-wc) v0
    set v2 := applyU O PX idxs cs v1
    set v3 := O.Y (τ.idx i) wc v2
    have e3 : toVec τ v3 = ((yUnit τ (ZMod p) (τ.idx i) wc * Uprod (idxs.map PX.alpha) cs *
        (yUnit τ (ZMod p) (τ.idx i) wc)⁻¹ : (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ) :
          Module.End (ZMod p) (RootModule τ (ZMod p))) (Finsupp.single (labelAt τ b) 1) := by
      rw [Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply,
        ← toVec_single_one]
      have e2 : toVec τ v2 = (Uprod (idxs.map PX.alpha) cs).val (toVec τ v1) :=
        (applyU_apply O PX hPX idxs hg cs v1).symm
      have e1 : toVec τ v1 = yOp τ (ZMod p) (τ.idx i) (-wc) (toVec τ v0) := O.hY _ _ _
      have e3' : toVec τ v3 = yOp τ (ZMod p) (τ.idx i) wc (toVec τ v2) := O.hY _ _ _
      rw [e3', e2, e1]
      rfl
    rw [← e3, toVec_apply τ v3 (fun e he => hN ▸ hv e he) (hN ▸ hb')]
    exact hcoef

end CFSG.LeanEval.Ore.ExcResidue.RM
