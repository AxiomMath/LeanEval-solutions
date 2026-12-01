module

public import LeanEval.Ore.Lie.PSp.Borel

/-!
# PSp: auxiliary notions for the LU/Gauss decomposition

The swap `sw : inl i ↔ inr i` on the index type `Fin n ⊕ Fin n`, the sign function `sgn`, the position function `pos`, and the anti-transpose `A ↦ -(J Aᵀ J)` (`st`) with their basic identities, used to decompose symplectic matrices.
-/

public section

namespace CFSG.LeanEval.Ore.PSpGauss

open PSpTorus Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- the swap `inl i ↔ inr i` -/
def sw : Fin n ⊕ Fin n → Fin n ⊕ Fin n := Sum.elim Sum.inr Sum.inl

def sgn (K : Type) [Field K] : Fin n ⊕ Fin n → K := Sum.elim (fun _ => 1) (fun _ => -1)

lemma pos_sw (a : Fin n ⊕ Fin n) : pos n (sw a) = 2 * n - 1 - pos n a := by
  rcases a with i | i <;> simp only [sw, pos, Sum.elim_inl, Sum.elim_inr] <;>
    have := i.2 <;> omega

lemma JXJ_apply (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (a b) :
    (Jm n K * X * Jm n K) a b = -(sgn K a * sgn K b * X (sw a) (sw b)) := by
  rcases a with i | i <;> rcases b with j | j <;>
  simp [Jm, sgn, sw, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply,
    Matrix.of_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- `A ↦ -(J Aᵀ J)` -/
def st (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  -(Jm n K * Aᵀ * Jm n K)

lemma st_apply (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (a b) :
    st A a b = sgn K a * sgn K b * A (sw b) (sw a) := by
  simp [st, JXJ_apply]

lemma sgn_mul_self (a : Fin n ⊕ Fin n) : sgn K a * sgn K a = (1 : K) := by
  rcases a with i | i <;> simp [sgn]

lemma sw_sw (a : Fin n ⊕ Fin n) : sw (sw a) = a := by rcases a with i | i <;> rfl

lemma pos_lt (a : Fin n ⊕ Fin n) : pos n a < 2 * n := by
  rcases a with i | i <;> simp only [pos, Sum.elim_inl, Sum.elim_inr] <;> have := i.2 <;> omega

lemma isLoUni_st {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (h : IsLoUni A) :
    IsLoUni (st A) := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have := pos_lt a; have := pos_lt b
    rw [st_apply, h.1 _ _ (by rw [pos_sw, pos_sw]; omega), mul_zero]
  · rw [st_apply, h.2, mul_one, sgn_mul_self]

lemma isUpUni_st {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (h : IsUpUni A) :
    IsUpUni (st A) := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have := pos_lt a; have := pos_lt b
    rw [st_apply, h.1 _ _ (by rw [pos_sw, pos_sw]; omega), mul_zero]
  · rw [st_apply, h.2, mul_one, sgn_mul_self]

lemma st_mul (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : st (A * B) = st B * st A := by
  have hJ := Jm_mul_Jm (n := n) (K := K)
  calc st (A * B) = -(Jm n K * (Bᵀ * Aᵀ) * Jm n K) := by simp [st, Matrix.transpose_mul]
    _ = (Jm n K * Bᵀ * (Jm n K * Jm n K) * Aᵀ * Jm n K) := by
        rw [hJ]; simp [Matrix.mul_assoc]
        
    _ = st B * st A := by
        simp only [st, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

lemma isSp_iff_st (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : IsSp M ↔ st M * M = 1 := by
  constructor
  · intro h; exact h.invertible
  · intro h
    have hJ := Jm_mul_Jm (n := n) (K := K)
    have h2 : Jm n K * (st M * M) = Jm n K := by rw [h, Matrix.mul_one]
    have : Jm n K * (st M * M) = - (Jm n K * Jm n K) * (Mᵀ * Jm n K * M) := by
      simp only [st, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [this, hJ] at h2
    simpa [IsSp] using h2

lemma upuni_det {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (h : IsUpUni A) :
    A.det = 1 := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := Equiv.ofBijective (fun a => ⟨pos n a, pos_lt a⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b hab => pos_injective (congrArg Fin.val hab), by simp [two_mul]⟩)
  have hb : (A.submatrix e.symm e.symm).BlockTriangular id := by
    intro i j hij
    have h1 : pos n (e.symm j) < pos n (e.symm i) := by
      have hi : pos n (e.symm i) = i.val := by
        have := congrArg Fin.val (e.apply_symm_apply i); exact this
      have hj : pos n (e.symm j) = j.val := by
        have := congrArg Fin.val (e.apply_symm_apply j); exact this
      rw [hi, hj]; exact hij
    exact h.1 _ _ h1
  rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_of_upperTriangular hb]
  simp [h.2]

lemma upuni_inv {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (h : IsUpUni A) :
    ∃ B, IsUpUni B ∧ A * B = 1 ∧ B * A = 1 := by
  have hb : A.BlockTriangular (pos n) := fun i j hij => h.1 i j hij
  have hu : IsUnit A.det := by rw [upuni_det h]; exact isUnit_one
  haveI : Invertible A := Matrix.invertibleOfIsUnitDet A hu
  have hi : A⁻¹.BlockTriangular (pos n) := Matrix.blockTriangular_inv_of_blockTriangular hb
  refine ⟨A⁻¹, ⟨fun a b hab => hi hab, fun a => ?_⟩, Matrix.mul_nonsing_inv _ hu,
    Matrix.nonsing_inv_mul _ hu⟩
  have h1 : (A * A⁻¹) a a = 1 := by rw [Matrix.mul_nonsing_inv _ hu]; simp
  rw [Matrix.mul_apply, Finset.sum_eq_single a] at h1
  · simpa [h.2] using h1
  · intro c _ hca
    rcases lt_or_gt_of_ne (fun e => hca (pos_injective e)) with hc | hc
    · rw [h.1 a c hc, zero_mul]
    · have : A⁻¹ c a = 0 := hi hc
      rw [this, mul_zero]
  · simp

lemma lo_up_eq_one {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hl : IsLoUni X)
    (hu : IsUpUni X) : X = 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [hl.2]
  · rw [Matrix.one_apply_ne hab]
    rcases lt_or_gt_of_ne (fun e => hab (pos_injective e)) with h | h
    · exact hl.1 a b h
    · exact hu.1 a b h

end CFSG.LeanEval.Ore.PSpGauss
