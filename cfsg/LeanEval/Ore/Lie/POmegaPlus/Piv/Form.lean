module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.Schur

/-!
# The polar form of `StatedQuadPlus m K` and its invariance under isometries
-/

public section

namespace CFSG.LeanEval.Ore.Piv

open CFSG.Open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- The polar form `B(u,v) = Q(u+v) - Q(u) - Q(v)`. -/
@[expose] def Bp (u v : Fin m ⊕ Fin m → K) : K :=
  ∑ i, (u (.inl i) * v (.inr i) + u (.inr i) * v (.inl i))

theorem Bp_comm (u v : Fin m ⊕ Fin m → K) : Bp u v = Bp v u := by
  unfold Bp; refine Finset.sum_congr rfl fun i _ => by ring

theorem Bp_add_left (u u' v : Fin m ⊕ Fin m → K) : Bp (u + u') v = Bp u v + Bp u' v := by
  unfold Bp; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp; ring

theorem Bp_add_right (u v v' : Fin m ⊕ Fin m → K) : Bp u (v + v') = Bp u v + Bp u v' := by
  rw [Bp_comm, Bp_add_left, Bp_comm v, Bp_comm v']

theorem Bp_smul_left (c : K) (u v : Fin m ⊕ Fin m → K) : Bp (c • u) v = c * Bp u v := by
  unfold Bp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp; ring

theorem Bp_smul_right (c : K) (u v : Fin m ⊕ Fin m → K) : Bp u (c • v) = c * Bp u v := by
  rw [Bp_comm, Bp_smul_left, Bp_comm]

theorem Bp_neg_left (u v : Fin m ⊕ Fin m → K) : Bp (-u) v = - Bp u v := by
  have := Bp_smul_left (-1 : K) u v; simpa using this

theorem Bp_neg_right (u v : Fin m ⊕ Fin m → K) : Bp u (-v) = - Bp u v := by
  rw [Bp_comm, Bp_neg_left, Bp_comm]

theorem Bp_sub_left (u u' v : Fin m ⊕ Fin m → K) : Bp (u - u') v = Bp u v - Bp u' v := by
  rw [sub_eq_add_neg, Bp_add_left, Bp_neg_left, ← sub_eq_add_neg]

theorem Bp_sub_right (u v v' : Fin m ⊕ Fin m → K) : Bp u (v - v') = Bp u v - Bp u v' := by
  rw [sub_eq_add_neg, Bp_add_right, Bp_neg_right, ← sub_eq_add_neg]

theorem Bp_self (v : Fin m ⊕ Fin m → K) : Bp v v = 2 * StatedQuadPlus m K v := by
  simp only [Bp, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem quad_add_Bp (u v : Fin m ⊕ Fin m → K) :
    StatedQuadPlus m K (u + v) = StatedQuadPlus m K u + StatedQuadPlus m K v + Bp u v := by
  simp only [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, Bp, Pi.add_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem quad_smul (c : K) (v : Fin m ⊕ Fin m → K) :
    StatedQuadPlus m K (c • v) = c * c * StatedQuadPlus m K v := by
  simp only [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem quad_neg (v : Fin m ⊕ Fin m → K) : StatedQuadPlus m K (-v) = StatedQuadPlus m K v := by
  have := quad_smul (-1 : K) v; simpa using this

theorem quad_sub_Bp (u v : Fin m ⊕ Fin m → K) :
    StatedQuadPlus m K (u - v) = StatedQuadPlus m K u + StatedQuadPlus m K v - Bp u v := by
  rw [sub_eq_add_neg, quad_add_Bp, quad_neg, Bp_neg_right]; ring

/-- Polar form is preserved by isometries. -/
theorem Bp_mulVec {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K}
    (hM : ∀ v, StatedQuadPlus m K (M *ᵥ v) = StatedQuadPlus m K v) (u v : Fin m ⊕ Fin m → K) :
    Bp (M *ᵥ u) (M *ᵥ v) = Bp u v := by
  have h1 := hM (u + v)
  rw [Matrix.mulVec_add, quad_add_Bp, quad_add_Bp, hM u, hM v] at h1
  linear_combination h1

theorem Bp_single_inl (u : Fin m ⊕ Fin m → K) (i : Fin m) :
    Bp u (Pi.single (.inl i) 1) = u (.inr i) := by
  unfold Bp
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply]
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem Bp_single_inr (u : Fin m ⊕ Fin m → K) (i : Fin m) :
    Bp u (Pi.single (.inr i) 1) = u (.inl i) := by
  unfold Bp
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply]
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem quad_single_inl (i : Fin m) : StatedQuadPlus m K (Pi.single (.inl i) 1) = 0 := by
  simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, Pi.single_apply]

theorem quad_single_inr (i : Fin m) : StatedQuadPlus m K (Pi.single (.inr i) 1) = 0 := by
  simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, Pi.single_apply]

@[simp] theorem Bp_zero_left (v : Fin m ⊕ Fin m → K) : Bp (0 : Fin m ⊕ Fin m → K) v = 0 := by
  simp [Bp]

@[simp] theorem Bp_zero_right (v : Fin m ⊕ Fin m → K) : Bp v (0 : Fin m ⊕ Fin m → K) = 0 := by
  simp [Bp]

@[simp] theorem quad_zero_vec : StatedQuadPlus m K (0 : Fin m ⊕ Fin m → K) = 0 := by
  simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore]

/-- Action of a `GL` element on vectors (notation helper). -/
@[expose] def glv (g : GL (Fin m ⊕ Fin m) K) (v : Fin m ⊕ Fin m → K) : Fin m ⊕ Fin m → K :=
  (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *ᵥ v

theorem glv_mul (a b : GL (Fin m ⊕ Fin m) K) (v : Fin m ⊕ Fin m → K) :
    glv (a * b) v = glv a (glv b v) := by
  simp [glv, Matrix.mulVec_mulVec]

theorem glv_one (v : Fin m ⊕ Fin m → K) : glv (1 : GL (Fin m ⊕ Fin m) K) v = v := by
  simp [glv]

theorem glv_inv_glv (a : GL (Fin m ⊕ Fin m) K) (v : Fin m ⊕ Fin m → K) : glv a⁻¹ (glv a v) = v := by
  rw [← glv_mul, inv_mul_cancel, glv_one]

theorem glv_glv_inv (a : GL (Fin m ⊕ Fin m) K) (v : Fin m ⊕ Fin m → K) : glv a (glv a⁻¹ v) = v := by
  rw [← glv_mul, mul_inv_cancel, glv_one]

theorem glv_add (a : GL (Fin m ⊕ Fin m) K) (u v : Fin m ⊕ Fin m → K) :
    glv a (u + v) = glv a u + glv a v := by simp [glv, Matrix.mulVec_add]

theorem glv_smul (a : GL (Fin m ⊕ Fin m) K) (c : K) (v : Fin m ⊕ Fin m → K) :
    glv a (c • v) = c • glv a v := by simp [glv, Matrix.mulVec_smul]

theorem glv_sub (a : GL (Fin m ⊕ Fin m) K) (u v : Fin m ⊕ Fin m → K) :
    glv a (u - v) = glv a u - glv a v := by simp [glv, Matrix.mulVec_sub]

theorem quad_glv {a : GL (Fin m ⊕ Fin m) K} (ha : a ∈ isoGrp (StatedQuadPlus m K))
    (v : Fin m ⊕ Fin m → K) : StatedQuadPlus m K (glv a v) = StatedQuadPlus m K v :=
  (mem_isoGrp_iff _ _).1 ha v

theorem Bp_glv {a : GL (Fin m ⊕ Fin m) K} (ha : a ∈ isoGrp (StatedQuadPlus m K))
    (u v : Fin m ⊕ Fin m → K) : Bp (glv a u) (glv a v) = Bp u v :=
  Bp_mulVec ((mem_isoGrp_iff _ _).1 ha) u v

theorem glv_coord (a : GL (Fin m ⊕ Fin m) K) (b c : Fin m ⊕ Fin m) :
    glv a (Pi.single c 1) b = (a : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) b c := by
  simp [glv, Matrix.mulVec_single_one]

end CFSG.LeanEval.Ore.Piv
