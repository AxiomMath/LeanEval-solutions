module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Pinned

/-!
# Pinned operators from an abstract faithful operator set (certified executable model, WP3)

`FOps` bundles executable versions of `xOp`, `yOp`, `infE` (for example ones that look columns up
in literal tables) together with proofs that they are faithful.  `pinEd` is `pinE` with the
`pdata` argument given explicitly (so that it can be a literal) and the operators taken from `O`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable (τ : Tag) (p : ℕ)

/-- Sparse-vector implementations `X`, `Y`, `E` of the operators `xOp`, `yOp`, `infE` on the root-model representation, with proofs that they agree with the dense versions under `toVec`. -/
structure FOps where
  X : Fin τ.rank → ZMod p → SV p → SV p
  Y : Fin τ.rank → ZMod p → SV p → SV p
  E : Fin τ.rank → SV p → SV p
  hX : ∀ i c v, toVec τ (X i c v) = xOp τ (ZMod p) i c (toVec τ v)
  hY : ∀ i c v, toVec τ (Y i c v) = yOp τ (ZMod p) i c (toVec τ v)
  hE : ∀ i v, toVec τ (E i v) = infE τ (ZMod p) i (toVec τ v)

/-- The reference operators. -/
@[expose] def FOps.ref : FOps τ p where
  X := applyX τ
  Y := applyY τ
  E := applyE τ
  hX := toVec_applyX τ
  hY := toVec_applyY τ
  hE := toVec_applyE τ

variable {τ p} (O : FOps τ p)

@[expose] def FOps.weyl (i : Fin τ.rank) (v : SV p) : SV p := O.X i 1 (O.Y i (-1) (O.X i 1 v))
@[expose] def FOps.weylInv (i : Fin τ.rank) (v : SV p) : SV p :=
  O.X i (-1) (O.Y i 1 (O.X i (-1) v))
@[expose] def FOps.word (w : List ℕ) (v : SV p) : SV p := w.foldl (fun acc a => O.weyl (τ.idx a) acc) v
@[expose] def FOps.wordInv (w : List ℕ) (v : SV p) : SV p :=
  w.foldr (fun a acc => O.weylInv (τ.idx a) acc) v

/-- `pinnedE α` applied to a sparse vector, with `d = pinnedData τ α` given. -/
@[expose] def FOps.pinEd (d : Fin τ.rank × List ℕ × ℤ) (v : SV p) : SV p :=
  smulSV (d.2.2 : ZMod p) (O.word d.2.1 (O.E d.1 (O.wordInv d.2.1 v)))

theorem FOps.weyl_apply (i : Fin τ.rank) (v : SV p) :
    ((weylElt τ (ZMod p) i 1 : (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ) :
      Module.End (ZMod p) (RootModule τ (ZMod p))) (toVec τ v) = toVec τ (O.weyl i v) := by
  simp [weylElt, FOps.weyl, Module.End.mul_apply, O.hX, O.hY]

theorem FOps.weylInv_apply (i : Fin τ.rank) (v : SV p) :
    (((weylElt τ (ZMod p) i 1)⁻¹ : (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ) :
      Module.End (ZMod p) (RootModule τ (ZMod p))) (toVec τ v) = toVec τ (O.weylInv i v) := by
  simp [weylElt, FOps.weylInv, Module.End.mul_apply, O.hX, O.hY]

theorem FOps.Uw_apply (w : List ℕ) (v : SV p) :
    (Uw τ p w).val (toVec τ v) = toVec τ (O.word w v) := by
  induction w generalizing v with
  | nil => simp [Uw, FOps.word]
  | cons a w ih =>
    have : Uw τ p (a :: w) = Uw τ p w * weylElt τ (ZMod p) (τ.idx a) 1 := by
      simp [Uw]
    rw [this, Units.val_mul, Module.End.mul_apply, O.weyl_apply, ih]
    rfl

theorem FOps.Uw_inv_apply (w : List ℕ) (v : SV p) :
    ((Uw τ p w)⁻¹ : (Module.End (ZMod p) (RootModule τ (ZMod p)))ˣ).val (toVec τ v) =
      toVec τ (O.wordInv w v) := by
  induction w generalizing v with
  | nil => simp [Uw, FOps.wordInv]
  | cons a w ih =>
    have : Uw τ p (a :: w) = Uw τ p w * weylElt τ (ZMod p) (τ.idx a) 1 := by
      simp [Uw]
    rw [this, mul_inv_rev, Units.val_mul, Module.End.mul_apply, ih, O.weylInv_apply]
    rfl

theorem FOps.pinEd_apply (α : Fin τ.rank → ℤ) (d : Fin τ.rank × List ℕ × ℤ)
    (hd : pinnedData τ α = d) (v : SV p) :
    pinnedE τ (ZMod p) α (toVec τ v) = toVec τ (O.pinEd d v) := by
  have h : pinnedE τ (ZMod p) α = ((pinnedData τ α).2.2 : ZMod p) •
      ((Uw τ p (pinnedData τ α).2.1).val * infE τ (ZMod p) (pinnedData τ α).1 *
        ((Uw τ p (pinnedData τ α).2.1)⁻¹).val) := rfl
  rw [h, hd, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, O.Uw_inv_apply,
    ← O.hE, O.Uw_apply, FOps.pinEd, toVec_smulSV]

end CFSG.LeanEval.Ore.ExcResidue.RM
