module

public import LeanEval.Ore.Lie.POmegaOdd.Form

/-!
# Eichler (Siegel) transformations `E(e,w)` in the odd split model
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

local notation "Qf" => StatedQuadOdd n K

/-- `E(e,w)(x) = x + B(x,e) w - B(x,w) e - Q(w) B(x,e) e`. -/
@[expose] def eichFun (e w x : Ix n → K) : Ix n → K :=
  x + Bf x e • w - Bf x w • e - (Qf w * Bf x e) • e

theorem Bf_sub_right (u v w : Ix n → K) : Bf u (v - w) = Bf u v - Bf u w := by
  rw [Bf_comm, Bf_sub_left, Bf_comm v, Bf_comm w]

theorem Bf_zero_left (w : Ix n → K) : Bf 0 w = 0 := by
  have := Bf_smul_left (0 : K) 0 w; simpa using this

theorem Bf_eichFun_left (e w x y : Ix n → K) :
    Bf (eichFun e w x) y = Bf x y + Bf x e * Bf w y - Bf x w * Bf e y - Qf w * Bf x e * Bf e y := by
  unfold eichFun
  simp only [Bf_sub_left, Bf_add_left, Bf_smul_left]

theorem Q_eichFun (e w x : Ix n → K) (he : Qf e = 0) (hew : Bf e w = 0) :
    Qf (eichFun e w x) = Qf x := by
  have hee : Bf e e = 0 := by rw [Bf_self, he]; ring
  have hwe : Bf w e = 0 := by rw [Bf_comm]; exact hew
  have hww : Bf w w = 2 * Qf w := Bf_self w
  have e1 : eichFun e w x = (x + Bf x e • w) + (-(Bf x w) - Qf w * Bf x e) • e := by
    unfold eichFun; module
  rw [e1, Q_add, Q_add, Q_smul, Q_smul, he, Bf_add_left, Bf_smul_left, Bf_smul_right,
    Bf_smul_right, Bf_smul_right, hwe, Bf_comm x e]
  ring

theorem eichFun_add (e w x y : Ix n → K) :
    eichFun e w (x + y) = eichFun e w x + eichFun e w y := by
  unfold eichFun
  simp only [Bf_add_left, add_smul, mul_add]
  module

theorem eichFun_smul (e w : Ix n → K) (c : K) (x : Ix n → K) :
    eichFun e w (c • x) = c • eichFun e w x := by
  unfold eichFun
  simp only [Bf_smul_left, mul_smul_comm, smul_sub, smul_add, smul_smul, mul_assoc]
  module

/-- `E(e,w)` as a linear map. -/
@[expose] def eichLin (e w : Ix n → K) : (Ix n → K) →ₗ[K] (Ix n → K) where
  toFun := eichFun e w
  map_add' := eichFun_add e w
  map_smul' := eichFun_smul e w

theorem eichFun_neg_eichFun (e w x : Ix n → K) (he : Qf e = 0) (hew : Bf e w = 0) :
    eichFun e (-w) (eichFun e w x) = x := by
  have hee : Bf e e = 0 := by rw [Bf_self, he]; ring
  have hwe : Bf w e = 0 := by rw [Bf_comm]; exact hew
  have hQ : Qf (-w) = Qf w := by
    have := Q_smul (-1 : K) w
    simpa using this
  unfold eichFun
  have hs : Bf (x + Bf x e • w - Bf x w • e - (Qf w * Bf x e) • e) e = Bf x e := by
    simp only [Bf_sub_left, Bf_add_left, Bf_smul_left, hwe, hee]; ring
  have ht : Bf (x + Bf x e • w - Bf x w • e - (Qf w * Bf x e) • e) (-w) =
      -(Bf x w) - 2 * Qf w * Bf x e := by
    have hw' : Bf w w = 2 * Qf w := Bf_self w
    have : Bf (x + Bf x e • w - Bf x w • e - (Qf w * Bf x e) • e) (-w) =
        - Bf (x + Bf x e • w - Bf x w • e - (Qf w * Bf x e) • e) w := by
      have := Bf_smul_right (-1 : K) (x + Bf x e • w - Bf x w • e - (Qf w * Bf x e) • e) w
      simpa using this
    rw [this]
    simp only [Bf_sub_left, Bf_add_left, Bf_smul_left, hew, hw', hwe, hee]
    ring
  rw [hs, ht, hQ]
  module

end CFSG.LeanEval.Ore
