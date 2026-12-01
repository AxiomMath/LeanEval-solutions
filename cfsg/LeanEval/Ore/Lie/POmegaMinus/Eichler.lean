module

public import LeanEval.Ore.Lie.POmegaMinus.Form

/-!
# Eichler transformations `E(e,w)` in the minus model
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K] (b c : K)

local notation "Qf" => Q m K b c

/-- `E(e,w)(x) = x + B(x,e) w - B(x,w) e - Q(w) B(x,e) e`. -/
@[expose] def eichFun (e w x : Idx m → K) : Idx m → K :=
  x + Bf b c x e • w - Bf b c x w • e - (Qf w * Bf b c x e) • e

theorem Bf_zero_left (w : Idx m → K) : Bf b c 0 w = 0 := by
  have := Bf_smul_left (b := b) (c := c) (0 : K) 0 w; simpa using this

theorem Bf_eichFun_left (e w x y : Idx m → K) :
    Bf b c (eichFun b c e w x) y = Bf b c x y + Bf b c x e * Bf b c w y - Bf b c x w * Bf b c e y - Qf w * Bf b c x e * Bf b c e y := by
  unfold eichFun
  simp only [Bf_sub_left, Bf_add_left, Bf_smul_left]

theorem Q_eichFun (e w x : Idx m → K) (he : Qf e = 0) (hew : Bf b c e w = 0) :
    Qf (eichFun b c e w x) = Qf x := by
  have hee : Bf b c e e = 0 := by rw [Bf_self, he]; ring
  have hwe : Bf b c w e = 0 := by rw [Bf_comm]; exact hew
  have hww : Bf b c w w = 2 * Qf w := Bf_self w
  have e1 : eichFun b c e w x = (x + Bf b c x e • w) + (-(Bf b c x w) - Qf w * Bf b c x e) • e := by
    unfold eichFun; module
  rw [e1, Q_add, Q_add, Q_smul, Q_smul, he, Bf_add_left, Bf_smul_left, Bf_smul_right,
    Bf_smul_right, Bf_smul_right, hwe, Bf_comm (v := x) (w := e)]
  ring

theorem eichFun_add (e w x y : Idx m → K) :
    eichFun b c e w (x + y) = eichFun b c e w x + eichFun b c e w y := by
  unfold eichFun
  simp only [Bf_add_left, add_smul, mul_add]
  module

theorem eichFun_smul (e w : Idx m → K) (r : K) (x : Idx m → K) :
    eichFun b c e w (r • x) = r • eichFun b c e w x := by
  unfold eichFun
  simp only [Bf_smul_left, mul_smul_comm, smul_sub, smul_add, smul_smul, mul_assoc]
  module

/-- `E(e,w)` as a linear map. -/
@[expose] def eichLin (e w : Idx m → K) : (Idx m → K) →ₗ[K] (Idx m → K) where
  toFun := eichFun b c e w
  map_add' := eichFun_add b c e w
  map_smul' := fun r x => eichFun_smul b c e w r x

theorem eichFun_neg_eichFun (e w x : Idx m → K) (he : Qf e = 0) (hew : Bf b c e w = 0) :
    eichFun b c e (-w) (eichFun b c e w x) = x := by
  have hee : Bf b c e e = 0 := by rw [Bf_self, he]; ring
  have hwe : Bf b c w e = 0 := by rw [Bf_comm]; exact hew
  have hQ : Qf (-w) = Qf w := by
    have := Q_smul (b := b) (c := c) (-1 : K) w
    simpa using this
  unfold eichFun
  have hs : Bf b c (x + Bf b c x e • w - Bf b c x w • e - (Qf w * Bf b c x e) • e) e = Bf b c x e := by
    simp only [Bf_sub_left, Bf_add_left, Bf_smul_left, hwe, hee]; ring
  have ht : Bf b c (x + Bf b c x e • w - Bf b c x w • e - (Qf w * Bf b c x e) • e) (-w) =
      -(Bf b c x w) - 2 * Qf w * Bf b c x e := by
    have hw' : Bf b c w w = 2 * Qf w := Bf_self w
    have : Bf b c (x + Bf b c x e • w - Bf b c x w • e - (Qf w * Bf b c x e) • e) (-w) =
        - Bf b c (x + Bf b c x e • w - Bf b c x w • e - (Qf w * Bf b c x e) • e) w := by
      have := Bf_smul_right (b := b) (c := c) (-1 : K) (x + Bf b c x e • w - Bf b c x w • e - (Qf w * Bf b c x e) • e) w
      simpa using this
    rw [this]
    simp only [Bf_sub_left, Bf_add_left, Bf_smul_left, hew, hw', hwe, hee]
    ring
  rw [hs, ht, hQ]
  module

end CFSG.LeanEval.Ore.OmegaMinus
