module

public import CFSG.Open.StatedDefs

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.SpClass

open Matrix CFSG.Open

variable {K : Type} [Field K] {n : ℕ}

/-- The Gram matrix of the standard symplectic form. -/
@[expose] def Jm (n : ℕ) (K : Type) [Field K] : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The symplectic form. -/
@[expose] def B (x y : Fin n ⊕ Fin n → K) : K := x ⬝ᵥ (Jm n K *ᵥ y)

theorem B_eq (x y : Fin n ⊕ Fin n → K) :
    B x y = ∑ i, (x (Sum.inl i) * y (Sum.inr i) - x (Sum.inr i) * y (Sum.inl i)) := by
  simp [B, Jm, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_sub_distrib, Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]

theorem B_skew (x y : Fin n ⊕ Fin n → K) : B x y = - B y x := by
  rw [B_eq, B_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem B_self (x : Fin n ⊕ Fin n → K) : B x x = 0 := by
  rw [B_eq]
  exact Finset.sum_eq_zero fun i _ => by ring

theorem matrix_ext_of_form {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι K}
    (h : ∀ x y : ι → K, x ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ (N *ᵥ y)) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one] using this

/-- `B (A x) (A y) = x ⬝ (Aᵀ J A) y`. -/
theorem B_mulVec (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (x y : Fin n ⊕ Fin n → K) :
    B (A *ᵥ x) (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * Jm n K * A) *ᵥ y) := by
  unfold B
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec, Matrix.mul_assoc]

theorem mulVec_form_iff (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    Aᵀ * Jm n K * A = Jm n K ↔ ∀ x y, B (A *ᵥ x) (A *ᵥ y) = B x y := by
  constructor
  · intro h x y; rw [B_mulVec, h]; rfl
  · intro h
    apply matrix_ext_of_form
    intro x y
    rw [← B_mulVec]; exact h x y

/-- The isometry group of `B` as a subgroup of `GL`. -/
@[expose] def isoSp (n : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n ⊕ Fin n) K) where
  carrier := {A | ∀ x y, B (A.val *ᵥ x) (A.val *ᵥ y) = B x y}
  mul_mem' := by
    intro A C hA hC x y
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, hC]
  one_mem' := by
    intro x y
    simp only [Units.val_one, Matrix.one_mulVec]
  inv_mem' := by
    intro A hA x y
    have h1 := hA (A⁻¹.val *ᵥ x) (A⁻¹.val *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
    exact h1.symm

theorem mem_isoSp {A : GL (Fin n ⊕ Fin n) K} :
    A ∈ isoSp n K ↔ ∀ x y, B (A.val *ᵥ x) (A.val *ᵥ y) = B x y := by exact Iff.rfl

theorem statedSp_eq : StatedSp n K = isoSp n K := by
  apply le_antisymm
  · unfold StatedSp
    rw [Subgroup.closure_le]
    intro A hA
    exact (mulVec_form_iff A.val).1 hA
  · intro A hA
    unfold StatedSp
    exact Subgroup.subset_closure ((mulVec_form_iff A.val).2 hA)

theorem matrix_ext_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι K}
    (h : ∀ x : ι → K, M *ᵥ x = N *ᵥ x) : M = N :=
  matrix_ext_of_form fun x y => by rw [h y]

theorem B_add_left (x x' y : Fin n ⊕ Fin n → K) : B (x + x') y = B x y + B x' y := by
  simp [B, add_dotProduct]

theorem B_add_right (x y y' : Fin n ⊕ Fin n → K) : B x (y + y') = B x y + B x y' := by
  simp [B, dotProduct_add, Matrix.mulVec_add]

theorem B_smul_left (c : K) (x y : Fin n ⊕ Fin n → K) : B (c • x) y = c * B x y := by
  simp [B, smul_dotProduct]

theorem B_smul_right (c : K) (x y : Fin n ⊕ Fin n → K) : B x (c • y) = c * B x y := by
  simp [B, dotProduct_smul, Matrix.mulVec_smul]

theorem vmv_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (a b x : ι → K) :
    Matrix.vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_comm,
    mul_left_comm]

/-- Matrix of the transvection `x ↦ x + B(x,v) v`. -/
@[expose] def tvMat (v : Fin n ⊕ Fin n → K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  1 + Matrix.vecMulVec v (Jm n K *ᵥ v)

@[expose] def tvInv (v : Fin n ⊕ Fin n → K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  1 - Matrix.vecMulVec v (Jm n K *ᵥ v)

theorem tvMat_mulVec (v x : Fin n ⊕ Fin n → K) : tvMat v *ᵥ x = x + B x v • v := by
  simp [tvMat, Matrix.add_mulVec, vmv_mulVec, B, dotProduct_comm]

theorem tvInv_mulVec (v x : Fin n ⊕ Fin n → K) : tvInv v *ᵥ x = x - B x v • v := by
  simp [tvInv, Matrix.sub_mulVec, vmv_mulVec, B, dotProduct_comm]

theorem B_sub_smul (v x : Fin n ⊕ Fin n → K) : B (x - B x v • v) v = B x v := by
  rw [sub_eq_add_neg, B_add_left, ← neg_smul, B_smul_left, B_self]; simp

theorem B_add_smul (v x : Fin n ⊕ Fin n → K) : B (x + B x v • v) v = B x v := by
  rw [B_add_left, B_smul_left, B_self]; simp

theorem tv_val_inv (v : Fin n ⊕ Fin n → K) : tvMat v * tvInv v = 1 := by
  apply matrix_ext_mulVec; intro x
  rw [← Matrix.mulVec_mulVec, tvInv_mulVec, tvMat_mulVec, B_sub_smul, Matrix.one_mulVec]
  abel

theorem tv_inv_val (v : Fin n ⊕ Fin n → K) : tvInv v * tvMat v = 1 := by
  apply matrix_ext_mulVec; intro x
  rw [← Matrix.mulVec_mulVec, tvMat_mulVec, tvInv_mulVec, B_add_smul, Matrix.one_mulVec]
  abel

/-- The transvection as an element of `GL`. -/
@[expose] def tvGL (v : Fin n ⊕ Fin n → K) : GL (Fin n ⊕ Fin n) K where
  val := tvMat v
  inv := tvInv v
  val_inv := tv_val_inv v
  inv_val := tv_inv_val v

theorem tvGL_mulVec (v x : Fin n ⊕ Fin n → K) : (tvGL v).val *ᵥ x = x + B x v • v :=
  tvMat_mulVec v x

theorem tvGL_mem (v : Fin n ⊕ Fin n → K) : tvGL v ∈ isoSp n K := by
  intro x y
  show B ((tvGL v).val *ᵥ x) ((tvGL v).val *ᵥ y) = B x y
  rw [tvGL_mulVec, tvGL_mulVec, B_add_left, B_add_right, B_add_right, B_smul_left, B_smul_right,
    B_smul_right, B_smul_left, B_self, B_skew v y]
  ring

theorem conj_tvGL {A : GL (Fin n ⊕ Fin n) K} (hA : A ∈ isoSp n K) (v : Fin n ⊕ Fin n → K) :
    A * tvGL v * A⁻¹ = tvGL (A.val *ᵥ v) := by
  apply Units.ext
  apply matrix_ext_mulVec; intro x
  have h := hA (A⁻¹.val *ᵥ x) v
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at h
  simp only [Units.val_mul]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  show A.val *ᵥ ((tvGL v).val *ᵥ (A⁻¹.val *ᵥ x)) = _
  rw [tvGL_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.mul_inv,
    Matrix.one_mulVec, ← h]
  exact (tvGL_mulVec _ x).symm

/-- The transvection as an element of `StatedSp`. -/
@[expose] def tvS (v : Fin n ⊕ Fin n → K) : StatedSp n K :=
  ⟨tvGL v, by rw [statedSp_eq]; exact tvGL_mem v⟩

/-- Its image in the projective group. -/
@[expose] noncomputable def F (v : Fin n ⊕ Fin n → K) : StatedProj (StatedSp n K) :=
  QuotientGroup.mk (tvS v)

theorem F_ne_one (hn : 1 ≤ n) : F (Pi.single (Sum.inl ⟨0, hn⟩) 1 : Fin n ⊕ Fin n → K) ≠ 1 := by
  intro h
  have h1 := (QuotientGroup.eq_one_iff (tvS (Pi.single (Sum.inl ⟨0, hn⟩) 1 : Fin n ⊕ Fin n → K))).mp h
  have h2 : tvGL (Pi.single (Sum.inl ⟨0, hn⟩) 1 : Fin n ⊕ Fin n → K) ∈ StatedScalars (Fin n ⊕ Fin n) K :=
    h1
  obtain ⟨u, hu⟩ := h2
  set e0 : Fin n ⊕ Fin n → K := Pi.single (Sum.inl ⟨0, hn⟩) 1 with he0
  set x : Fin n ⊕ Fin n → K := Pi.single (Sum.inr ⟨0, hn⟩) 1 with hx
  have h3 : (tvGL e0).val *ᵥ x = (u : K) • x := by
    rw [← hu]
    ext i
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.mulVec, dotProduct, Matrix.scalar_apply,
      Matrix.diagonal_apply]
  rw [tvGL_mulVec] at h3
  have h4 := congrFun h3 (Sum.inl ⟨0, hn⟩)
  have hB : B x e0 = -1 := by
    rw [B_eq]
    simp [he0, hx, Finset.sum_sub_distrib, Pi.single_apply]
  rw [hB] at h4
  simp [he0, hx, Pi.single_apply] at h4

theorem class_subset (hn : 1 ≤ n) (h : StatedProj (StatedSp n K))
    (hh : IsConj (F (Pi.single (Sum.inl ⟨0, hn⟩) 1 : Fin n ⊕ Fin n → K)) h) :
    h ∈ Set.range (F (n := n) (K := K)) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hh
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨A.1.val *ᵥ (Pi.single (Sum.inl ⟨0, hn⟩) 1), ?_⟩
  rw [← hc]
  show QuotientGroup.mk (tvS _) = QuotientGroup.mk A * QuotientGroup.mk (tvS _) * (QuotientGroup.mk A)⁻¹
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  apply Subtype.ext
  have hA : A.1 ∈ isoSp n K := by rw [← statedSp_eq]; exact A.2
  exact (conj_tvGL hA _).symm

/-- **(a) for `PSp(2n, K)`**: a transvection has at most `|K|^(2n)` conjugates. -/
theorem psp_class [Finite K] (hn : 1 ≤ n) :
    ∃ g : StatedProj (StatedSp n K), g ≠ 1 ∧
      Nat.card {h // IsConj g h} ≤ Nat.card K ^ (2 * n) := by
  classical
  refine ⟨F (Pi.single (Sum.inl ⟨0, hn⟩) 1), F_ne_one hn, ?_⟩
  letI : Fintype K := Fintype.ofFinite K
  have h1 : Nat.card {h // IsConj (F (Pi.single (Sum.inl ⟨0, hn⟩) 1 : Fin n ⊕ Fin n → K)) h} ≤
      Nat.card (Set.range (F (n := n) (K := K))) :=
    Nat.card_le_card_of_injective (fun h => ⟨h.1, class_subset hn h.1 h.2⟩) (fun a b e =>
      Subtype.ext (by simpa using congrArg Subtype.val e))
  have h2 : Nat.card (Set.range (F (n := n) (K := K))) ≤ Nat.card (Fin n ⊕ Fin n → K) :=
    Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := F (n := n) (K := K)))
  have h3 : Nat.card (Fin n ⊕ Fin n → K) = Nat.card K ^ (2 * n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Nat.card_eq_fintype_card]
    simp [two_mul]
  omega

end CFSG.Applications.LeanEval.FiveTransitive.SpClass
