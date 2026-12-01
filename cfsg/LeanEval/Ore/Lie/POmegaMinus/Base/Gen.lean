module

public import LeanEval.Ore.Lie.POmegaMinus.Base.Hom

/-!
# Similitude-free extension: the action of `D ∈ M₂(F)` with `det D · σ(det D) = 1`, and the
transpose involution `τ`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus.Base

open Matrix

variable {K : Type} [Field K] [Finite K] (b c : K) [Fact (Irreducible (fp b c))]

/-- the condition `N(det D) = 1`. -/
@[expose] def NOne (D : Matrix (Fin 2) (Fin 2) (F b c)) : Prop := D.det * sg b c D.det = 1

@[expose] noncomputable def actG (D : Matrix (Fin 2) (Fin 2) (F b c)) (v : Idx 1 → K) : Idx 1 → K :=
  Classical.choose (herm_exists b c (herm_conj b c (Phi_herm b c v) D))

theorem actG_spec (D : Matrix (Fin 2) (Fin 2) (F b c)) (v : Idx 1 → K) :
    Phi b c (actG b c D v) = D * Phi b c v * ct b c D :=
  Classical.choose_spec (herm_exists b c (herm_conj b c (Phi_herm b c v) D))

theorem actG_add (D : Matrix (Fin 2) (Fin 2) (F b c)) (v w : Idx 1 → K) :
    actG b c D (v + w) = actG b c D v + actG b c D w := by
  apply Phi_inj b c
  rw [Phi_add, actG_spec, actG_spec, actG_spec, Phi_add]
  noncomm_ring

theorem actG_smul (D : Matrix (Fin 2) (Fin 2) (F b c)) (r : K) (v : Idx 1 → K) :
    actG b c D (r • v) = r • actG b c D v := by
  apply Phi_inj b c
  rw [Phi_smul, actG_spec, actG_spec, Phi_smul]
  simp [Matrix.mul_smul, Matrix.smul_mul]

theorem actG_mul (D E : Matrix (Fin 2) (Fin 2) (F b c)) (v : Idx 1 → K) :
    actG b c (D * E) v = actG b c D (actG b c E v) := by
  apply Phi_inj b c
  rw [actG_spec, actG_spec, actG_spec, ct_mul]
  simp only [Matrix.mul_assoc]

theorem actG_one (v : Idx 1 → K) : actG b c 1 v = v := by
  apply Phi_inj b c
  rw [actG_spec]
  simp [ct]

theorem Q_actG (D : Matrix (Fin 2) (Fin 2) (F b c)) (hD : NOne b c D) (v : Idx 1 → K) :
    Q 1 K b c (actG b c D v) = Q 1 K b c v := by
  apply alg_inj b c
  have h := congrArg Matrix.det (actG_spec b c D v)
  rw [det_Phi, Matrix.det_mul, Matrix.det_mul, det_Phi] at h
  have hc : (ct b c D).det = sg b c D.det := by
    unfold ct
    rw [Matrix.det_transpose]
    exact (RingHom.map_det (sg b c : F b c →+* F b c) D).symm
  rw [hc] at h
  have : (-(algebraMap K (F b c)) (Q 1 K b c v)) * (D.det * sg b c D.det) = -(algebraMap K (F b c)) (Q 1 K b c v) := by
    rw [hD, mul_one]
  rw [← neg_inj, h]
  linear_combination this

theorem act_eq_actG (A : SpecialLinearGroup (Fin 2) (F b c)) (v : Idx 1 → K) :
    act b c A v = actG b c (A : Matrix (Fin 2) (Fin 2) (F b c)) v := by
  apply Phi_inj b c
  rw [act_spec, actG_spec]

/-- the transpose involution on `K⁴`: `w ↦ σ w`. -/
@[expose] noncomputable def tau (v : Idx 1 → K) : Idx 1 → K :=
  Classical.choose (herm_exists b c (H := (Phi b c v)ᵀ) (by
    ext i j; have := congrFun (congrFun (Phi_herm b c v) j) i
    simp [Herm, ct] at this ⊢; simpa [ct] using this))

end CFSG.LeanEval.Ore.OmegaMinus.Base
