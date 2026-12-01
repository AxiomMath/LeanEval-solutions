module

public import LeanEval.Ore.Lie.POmegaMinus.Eichler
public import LeanEval.Ore.Lie.POmegaMinus.IsoG

/-!
# Action on vectors and `E(e,w)` as an element of `GL` (minus model)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K] (b c : K)

local notation "Qf" => Q m K b c

/-- Action of `GL` on vectors. -/
@[expose] def act (g : GL (Idx m) K) (v : Idx m → K) : Idx m → K :=
  Matrix.mulVec (g : Matrix (Idx m) (Idx m) K) v

theorem act_mul (g h : GL (Idx m) K) (v : Idx m → K) : act (g * h) v = act g (act h v) := by
  unfold act; rw [Units.val_mul, Matrix.mulVec_mulVec]

theorem act_one (v : Idx m → K) : act (1 : GL (Idx m) K) v = v := by
  unfold act; simp

theorem act_inv_act (g : GL (Idx m) K) (v : Idx m → K) : act g⁻¹ (act g v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : GL (Idx m) K) (v : Idx m → K) : act g (act g⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_add (g : GL (Idx m) K) (v w : Idx m → K) : act g (v + w) = act g v + act g w :=
  Matrix.mulVec_add _ _ _

theorem act_smul (g : GL (Idx m) K) (r : K) (v : Idx m → K) : act g (r • v) = r • act g v :=
  Matrix.mulVec_smul _ _ _

theorem act_sub (g : GL (Idx m) K) (v w : Idx m → K) : act g (v - w) = act g v - act g w :=
  Matrix.mulVec_sub _ _ _

theorem Q_act_of_mem {g : GL (Idx m) K} (hg : g ∈ IsoG (Qf)) (v : Idx m → K) :
    Qf (act g v) = Qf v := hg v

/-- An isometry preserves the polar form (char ≠ 2 is not needed: polarisation). -/
theorem Bf_act_of_mem {g : GL (Idx m) K} (hg : g ∈ IsoG (Qf)) (v w : Idx m → K) :
    Bf b c (act g v) (act g w) = Bf b c v w := by
  have h1 := Q_add (b := b) (c := c) (act g v) (act g w)
  have h2 := Q_add (b := b) (c := c) v w
  rw [← act_add, Q_act_of_mem b c hg, Q_act_of_mem b c hg, Q_act_of_mem b c hg] at h1
  linear_combination h2 - h1

theorem Bf_neg_right (v w : Idx m → K) : Bf b c v (-w) = -Bf b c v w := by
  have := Bf_smul_right (b := b) (c := c) (-1 : K) v w
  simpa using this

theorem eichLin_comp_neg (e w : Idx m → K) (he : Qf e = 0) (hew : Bf b c e w = 0) :
    (eichLin b c e (-w)).comp (eichLin b c e w) = LinearMap.id :=
  LinearMap.ext fun x => eichFun_neg_eichFun b c e w x he hew

theorem eichLin_comp_neg' (e w : Idx m → K) (he : Qf e = 0) (hew : Bf b c e w = 0) :
    (eichLin b c e w).comp (eichLin b c e (-w)) = LinearMap.id := by
  have := eichLin_comp_neg b c e (-w) he (by rw [Bf_neg_right, hew, neg_zero])
  simpa using this

/-- `E(e,w)` as an element of `GL`. -/
@[expose] noncomputable def eichGL (e w : Idx m → K) (he : Qf e = 0) (hew : Bf b c e w = 0) :
    GL (Idx m) K :=
  ⟨LinearMap.toMatrix' (eichLin b c e w), LinearMap.toMatrix' (eichLin b c e (-w)), by
    rw [← LinearMap.toMatrix'_comp, eichLin_comp_neg' b c e w he hew, LinearMap.toMatrix'_id], by
    rw [← LinearMap.toMatrix'_comp, eichLin_comp_neg b c e w he hew, LinearMap.toMatrix'_id]⟩

theorem act_eichGL (e w : Idx m → K) (he : Qf e = 0) (hew : Bf b c e w = 0) (v : Idx m → K) :
    act (eichGL b c e w he hew) v = eichFun b c e w v := by
  unfold act eichGL
  exact LinearMap.toMatrix'_mulVec (eichLin b c e w) v

theorem eichGL_mem_iso (e w : Idx m → K) (he : Qf e = 0) (hew : Bf b c e w = 0) :
    eichGL b c e w he hew ∈ IsoG (Qf) := by
  rw [mem_isoG]
  intro v
  exact (by
    have := Q_eichFun b c e w v he hew
    rw [← act_eichGL b c e w he hew] at this
    exact this)

end CFSG.LeanEval.Ore.OmegaMinus
