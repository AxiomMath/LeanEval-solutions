module

public import LeanEval.Ore.Lie.POmegaOdd.Eichler

/-!
# Action on vectors and `E(e,w)` as an element of `GL`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

local notation "Qf" => StatedQuadOdd n K

/-- Action of `GL` on vectors. -/
@[expose] def act (g : GL (Ix n) K) (v : Ix n → K) : Ix n → K :=
  Matrix.mulVec (g : Matrix (Ix n) (Ix n) K) v

theorem act_mul (g h : GL (Ix n) K) (v : Ix n → K) : act (g * h) v = act g (act h v) := by
  unfold act; rw [Units.val_mul, Matrix.mulVec_mulVec]

theorem act_one (v : Ix n → K) : act (1 : GL (Ix n) K) v = v := by
  unfold act; simp

theorem act_inv_act (g : GL (Ix n) K) (v : Ix n → K) : act g⁻¹ (act g v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : GL (Ix n) K) (v : Ix n → K) : act g (act g⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_add (g : GL (Ix n) K) (v w : Ix n → K) : act g (v + w) = act g v + act g w :=
  Matrix.mulVec_add _ _ _

theorem act_smul (g : GL (Ix n) K) (c : K) (v : Ix n → K) : act g (c • v) = c • act g v :=
  Matrix.mulVec_smul _ _ _

theorem act_sub (g : GL (Ix n) K) (v w : Ix n → K) : act g (v - w) = act g v - act g w :=
  Matrix.mulVec_sub _ _ _

theorem Q_act_of_mem {g : GL (Ix n) K} (hg : g ∈ IsoGrp Qf) (v : Ix n → K) :
    Qf (act g v) = Qf v := hg v

/-- An isometry preserves the polar form (char ≠ 2 is not needed: polarisation). -/
theorem Bf_act_of_mem {g : GL (Ix n) K} (hg : g ∈ IsoGrp Qf) (v w : Ix n → K) :
    Bf (act g v) (act g w) = Bf v w := by
  have h1 := Q_add (act g v) (act g w)
  have h2 := Q_add v w
  rw [← act_add, Q_act_of_mem hg, Q_act_of_mem hg, Q_act_of_mem hg] at h1
  linear_combination h2 - h1

theorem Bf_neg_right (v w : Ix n → K) : Bf v (-w) = -Bf v w := by
  have := Bf_smul_right (-1 : K) v w
  simpa using this

theorem eichLin_comp_neg (e w : Ix n → K) (he : Qf e = 0) (hew : Bf e w = 0) :
    (eichLin e (-w)).comp (eichLin e w) = LinearMap.id :=
  LinearMap.ext fun x => eichFun_neg_eichFun e w x he hew

theorem eichLin_comp_neg' (e w : Ix n → K) (he : Qf e = 0) (hew : Bf e w = 0) :
    (eichLin e w).comp (eichLin e (-w)) = LinearMap.id := by
  have := eichLin_comp_neg e (-w) he (by rw [Bf_neg_right, hew, neg_zero])
  simpa using this

/-- `E(e,w)` as an element of `GL`. -/
@[expose] noncomputable def eichGL (e w : Ix n → K) (he : Qf e = 0) (hew : Bf e w = 0) :
    GL (Ix n) K :=
  ⟨LinearMap.toMatrix' (eichLin e w), LinearMap.toMatrix' (eichLin e (-w)), by
    rw [← LinearMap.toMatrix'_comp, eichLin_comp_neg' e w he hew, LinearMap.toMatrix'_id], by
    rw [← LinearMap.toMatrix'_comp, eichLin_comp_neg e w he hew, LinearMap.toMatrix'_id]⟩

theorem act_eichGL (e w : Ix n → K) (he : Qf e = 0) (hew : Bf e w = 0) (v : Ix n → K) :
    act (eichGL e w he hew) v = eichFun e w v := by
  unfold act eichGL
  exact LinearMap.toMatrix'_mulVec (eichLin e w) v

theorem eichGL_mem_iso (e w : Ix n → K) (he : Qf e = 0) (hew : Bf e w = 0) :
    eichGL e w he hew ∈ IsoGrp Qf := by
  rw [mem_isoGrp]
  intro v
  exact (by
    have := Q_eichFun e w v he hew
    rw [← act_eichGL e w he hew] at this
    exact this)

end CFSG.LeanEval.Ore
