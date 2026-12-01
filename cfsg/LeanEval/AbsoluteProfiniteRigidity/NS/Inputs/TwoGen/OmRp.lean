module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen.Skeleton
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Main

/-! # Generation of the unipotent radical `Rp` of the orthogonal model by Levi conjugates -/

@[expose] public section

namespace NikolovSegal.TwoGen.OmBdd

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem omp_u_mul (M₀ : Matrix κ κ K) (T T' : Matrix (Fin m) (Fin m) K) (N N' : Matrix κ (Fin m) K) :
    omp_u M₀ T N * omp_u M₀ T' N' = omp_u M₀ (T + T' - Nᵀ * (M₀ + M₀ᵀ) * N') (N + N') := by
  ext r c
  rcases r with (i | k) | j <;> rcases c with (i' | k') | j' <;>
    simp [omp_u, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.fromBlocks,
      Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
  all_goals first | ring1 | (simp only [mul_add, add_mul, Finset.sum_add_distrib]; ring1)

theorem omp_u_eq_blocks (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K) :
    omp_u M₀ T N = Matrix.fromBlocks (Matrix.fromBlocks 1 (-(Nᵀ * (M₀ + M₀ᵀ))) 0 1)
      (Matrix.fromRows T N) 0 1 := by
  ext r c
  rcases r with (i | k) | j <;> rfl

theorem dMat_mul_omp_u (M₀ : Matrix κ κ K) (a : GL (Fin m) K) (T : Matrix (Fin m) (Fin m) K)
    (N : Matrix κ (Fin m) K) :
    (dMat m κ a : Matrix (OI m κ) (OI m κ) K) * omp_u M₀ T N =
      omp_u M₀ ((a : Matrix (Fin m) (Fin m) K) * T * (a : Matrix (Fin m) (Fin m) K)ᵀ)
        (N * (a : Matrix (Fin m) (Fin m) K)ᵀ) * (dMat m κ a : Matrix (OI m κ) (OI m κ) K) := by
  have hb : (a : Matrix (Fin m) (Fin m) K)ᵀ *
      (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  rw [dMat_val, omp_u_eq_blocks, omp_u_eq_blocks, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.one_mul, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
  rw [Matrix.mul_assoc _ (_ᵀ) _, hb, Matrix.mul_one, Matrix.mul_assoc N, hb, Matrix.mul_one,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_neg,
    Matrix.mul_assoc]

/-- The `(V₀, Y)` block. -/
def Nmat (A : Matrix (OI m κ) (OI m κ) K) : Matrix κ (Fin m) K :=
  Matrix.of fun k j => A (.inl (.inr k)) (.inr j)

/-- The `(X, Y)` block. -/
def Tmat (A : Matrix (OI m κ) (OI m κ) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => A (.inl (.inl i)) (.inr j)

theorem Nmat_omp_u (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K) :
    Nmat (omp_u M₀ T N) = N := by
  ext k j; rfl

theorem Tmat_omp_u (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K) :
    Tmat (omp_u M₀ T N) = T := by
  ext k j; rfl

/-- The validity condition for `omp_u M₀ T N` to be an isometry. -/
def OmValid (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K) : Prop :=
  ∀ y, (T *ᵥ y) ⬝ᵥ y + (N *ᵥ y) ⬝ᵥ (M₀ *ᵥ (N *ᵥ y)) = 0

theorem omp_u_det (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K) :
    (omp_u M₀ T N).det ≠ 0 := by
  simp [omp_u, Matrix.det_fromBlocks_zero₂₁]

/-- `omp_u` as a `GL` element. -/
noncomputable def ompGL (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K)
    (N : Matrix κ (Fin m) K) : GL (OI m κ) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (omp_u M₀ T N) (omp_u_det M₀ T N)

@[simp] theorem ompGL_val (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K)
    (N : Matrix κ (Fin m) K) :
    ((ompGL M₀ T N : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) = omp_u M₀ T N := rfl

theorem ompGL_mul (M₀ : Matrix κ κ K) (T T' : Matrix (Fin m) (Fin m) K)
    (N N' : Matrix κ (Fin m) K) :
    ompGL M₀ T N * ompGL M₀ T' N' = ompGL M₀ (T + T' - Nᵀ * (M₀ + M₀ᵀ) * N') (N + N') :=
  Units.ext (omp_u_mul M₀ T T' N N')

theorem ompGL_mem (M₀ : Matrix κ κ K) {T : Matrix (Fin m) (Fin m) K} {N : Matrix κ (Fin m) K}
    (h : OmValid M₀ T N) : ompGL M₀ T N ∈ Rp m M₀ := by
  obtain ⟨u, hu, huc⟩ := omp_u_mem M₀ T N h
  have : u = ompGL M₀ T N := Units.ext huc
  rwa [← this]

theorem dMat_mul_ompGL (M₀ : Matrix κ κ K) (a : GL (Fin m) K) (T : Matrix (Fin m) (Fin m) K)
    (N : Matrix κ (Fin m) K) :
    dMat m κ a * ompGL M₀ T N = ompGL M₀ ((a : Matrix (Fin m) (Fin m) K) * T *
      (a : Matrix (Fin m) (Fin m) K)ᵀ) (N * (a : Matrix (Fin m) (Fin m) K)ᵀ) * dMat m κ a :=
  Units.ext (dMat_mul_omp_u M₀ a T N)

theorem Rp_entry {M₀ : Matrix κ κ K} {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (i j : OI m κ)
    (h : rk j ≤ rk i) : (u : Matrix (OI m κ) (OI m κ) K) i j = (1 : Matrix (OI m κ) (OI m κ) K) i j :=
  hu.2 i j h

theorem Rp_P_entry {M₀ : Matrix κ κ K} {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (i : Fin m)
    (k : κ) : (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inr k)) =
      -((Nmat (u : Matrix (OI m κ) (OI m κ) K))ᵀ * (M₀ + M₀ᵀ)) i k := by
  have h := omp_Pf_inv M₀ hu.1 (Pi.single (.inl (.inr k) : OI m κ) 1)
    (Pi.single (.inr i : OI m κ) 1)
  have hcol : ∀ c r, ((u : Matrix (OI m κ) (OI m κ) K) *ᵥ Pi.single c 1) r =
      (u : Matrix (OI m κ) (OI m κ) K) r c := fun c r => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have e1 : vy ((u : Matrix (OI m κ) (OI m κ) K) *ᵥ Pi.single (Sum.inl (Sum.inr k) : OI m κ) 1) = 0 := by
    funext r
    simp only [vy, hcol, Pi.zero_apply]
    rw [Rp_entry hu _ _ (by simp [rk])]
    simp
  have e2 : vy ((u : Matrix (OI m κ) (OI m κ) K) *ᵥ Pi.single (Sum.inr i : OI m κ) 1) =
      Pi.single i 1 := by
    funext r
    simp only [vy, hcol]
    rw [Rp_entry hu _ _ (by simp [rk])]
    simp [Matrix.one_apply, Pi.single_apply]
  have e3 : vz ((u : Matrix (OI m κ) (OI m κ) K) *ᵥ Pi.single (Sum.inl (Sum.inr k) : OI m κ) 1) =
      Pi.single k 1 := by
    funext r
    simp only [vz, hcol]
    rw [Rp_entry hu _ _ (by simp [rk])]
    simp [Matrix.one_apply, Pi.single_apply]
  have e4 : vz ((u : Matrix (OI m κ) (OI m κ) K) *ᵥ Pi.single (Sum.inr i : OI m κ) 1) =
      fun l => Nmat (u : Matrix (OI m κ) (OI m κ) K) l i := by
    funext r
    simp only [vz, hcol]
    rfl
  have e5 : vx ((u : Matrix (OI m κ) (OI m κ) K) *ᵥ Pi.single (Sum.inl (Sum.inr k) : OI m κ) 1) =
      fun r => (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl r)) (.inl (.inr k)) := by
    funext r
    simp only [vx, hcol]
  have e6 : (Pf M₀ (Pi.single (Sum.inl (Sum.inr k) : OI m κ) 1) (Pi.single (Sum.inr i : OI m κ) 1))
      = 0 := by
    simp [Pf, vx, vy, vz, Pi.single_apply]
  unfold Pf at h e6
  rw [e6, e1, e2, e3, e4, e5] at h
  simp at h
  have e7 : ((M₀ + M₀ᵀ) *ᵥ fun l => Nmat (u : Matrix (OI m κ) (OI m κ) K) l i) k =
      ((Nmat (u : Matrix (OI m κ) (OI m κ) K))ᵀ * (M₀ + M₀ᵀ)) i k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [← e7]
  linear_combination h

theorem Rp_repr {M₀ : Matrix κ κ K} {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) :
    (u : Matrix (OI m κ) (OI m κ) K) =
      omp_u M₀ (Tmat (u : Matrix (OI m κ) (OI m κ) K)) (Nmat (u : Matrix (OI m κ) (OI m κ) K)) := by
  ext r c
  rcases r with (i | k) | j <;> rcases c with (i' | k') | j'
  · rw [Rp_entry hu _ _ (by simp [rk])]; simp [omp_u, Matrix.one_apply]
  · rw [Rp_P_entry hu]; simp [omp_u]
  · rfl
  · rw [Rp_entry hu _ _ (by simp [rk])]; simp [omp_u, Matrix.one_apply]
  · rw [Rp_entry hu _ _ (by simp [rk])]; simp [omp_u, Matrix.one_apply]
  · rfl
  · rw [Rp_entry hu _ _ (by simp [rk])]; simp [omp_u, Matrix.one_apply]
  · rw [Rp_entry hu _ _ (by simp [rk])]; simp [omp_u, Matrix.one_apply]
  · rw [Rp_entry hu _ _ (by simp [rk])]; simp [omp_u, Matrix.one_apply]

theorem Rp_valid {M₀ : Matrix κ κ K} {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) :
    OmValid M₀ (Tmat (u : Matrix (OI m κ) (OI m κ) K)) (Nmat (u : Matrix (OI m κ) (OI m κ) K)) := by
  intro y
  have h := hu.1 (omp_ins 0 0 y)
  rw [Rp_repr hu, omp_u_mulVec] at h
  simpa [Qf] using h

theorem Rp_eq_ompGL {M₀ : Matrix κ κ K} {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) :
    u = ompGL M₀ (Tmat (u : Matrix (OI m κ) (OI m κ) K)) (Nmat (u : Matrix (OI m κ) (OI m κ) K)) :=
  Units.ext (Rp_repr hu)

/-- The rank-one root-type element attached to `z ∈ K^κ`, `w ∈ K^m`. -/
noncomputable def gEl (M₀ : Matrix κ κ K) (z : κ → K) (w : Fin m → K) : GL (OI m κ) K :=
  ompGL M₀ (-(z ⬝ᵥ M₀ *ᵥ z) • Matrix.vecMulVec w w) (Matrix.vecMulVec z w)

theorem gEl_valid (M₀ : Matrix κ κ K) (z : κ → K) (w : Fin m → K) :
    OmValid M₀ (-(z ⬝ᵥ M₀ *ᵥ z) • Matrix.vecMulVec w w) (Matrix.vecMulVec z w) := by
  intro y
  simp only [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    Matrix.vecMulVec_mulVec]
  ring

theorem gEl_mem (M₀ : Matrix κ κ K) (z : κ → K) (w : Fin m → K) : gEl M₀ z w ∈ Rp m M₀ :=
  ompGL_mem M₀ (gEl_valid M₀ z w)

theorem dMat_mul_gEl (M₀ : Matrix κ κ K) (a : GL (Fin m) K) (z : κ → K) (w : Fin m → K) :
    dMat m κ a * gEl M₀ z w = gEl M₀ z ((a : Matrix (Fin m) (Fin m) K) *ᵥ w) * dMat m κ a := by
  unfold gEl
  rw [dMat_mul_ompGL]
  congr 2
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMul_transpose]
  · rw [Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem gEl_zero (M₀ : Matrix κ κ K) (z : κ → K) : gEl M₀ z (0 : Fin m → K) = 1 := by
  apply Units.ext
  simp only [gEl, ompGL_val, Units.val_one, Matrix.vecMulVec_zero, smul_zero]
  ext r c
  rcases r with (i | k) | j <;> rcases c with (i' | k') | j' <;>
    simp [omp_u, Matrix.one_apply, Matrix.vecMulVec_apply]

section Gen

variable (M₀ : Matrix κ κ K) (R' : Subgroup (GL (OI m κ) K))

/-- The hypothesis: `R'` contains the Levi image of `SL_m`. -/
def HasLevi : Prop :=
  ∀ a : Matrix.SpecialLinearGroup (Fin m) K, dMat m κ (Matrix.SpecialLinearGroup.toGL a) ∈ R'

variable {M₀ R'}

theorem gEl_smul_mem (hd : HasLevi (m := m) (κ := κ) R') (a : Matrix.SpecialLinearGroup (Fin m) K)
    {z : κ → K} {w : Fin m → K} (h : gEl M₀ z w ∈ R') :
    gEl M₀ z ((a : Matrix (Fin m) (Fin m) K) *ᵥ w) ∈ R' := by
  have h1 := R'.mul_mem (R'.mul_mem (hd a) h) (R'.inv_mem (hd a))
  have h2 := dMat_mul_gEl M₀ (Matrix.SpecialLinearGroup.toGL a) z w
  have : gEl M₀ z ((a : Matrix (Fin m) (Fin m) K) *ᵥ w) =
      dMat m κ (Matrix.SpecialLinearGroup.toGL a) * gEl M₀ z w *
        (dMat m κ (Matrix.SpecialLinearGroup.toGL a))⁻¹ := by
    rw [h2]; simp
  rwa [this]

theorem tv_mulVec {i j : Fin m} (h : i ≠ j) (c : K) (v : Fin m → K) :
    ((Matrix.SpecialLinearGroup.transvection h c : Matrix.SpecialLinearGroup (Fin m) K) :
      Matrix (Fin m) (Fin m) K) *ᵥ v = v + (c * v j) • Pi.single i 1 := by
  show ((1 : Matrix (Fin m) (Fin m) K) + Matrix.single i j c) *ᵥ v = _
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  funext x
  simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, ite_and, ite_mul,
    Finset.sum_ite_eq, eq_comm]

theorem dg_mulVec {i j : Fin m} (h : i ≠ j) (c : K) (hc : c ≠ 0) (a : Fin m) :
    ((Matrix.SpecialLinearGroup.diag2n h c hc : Matrix.SpecialLinearGroup (Fin m) K) :
      Matrix (Fin m) (Fin m) K) *ᵥ Pi.single i 1 = Pi.single i c := by
  show Matrix.diagonal (fun k => if k = i then c else if k = j then c⁻¹ else 1) *ᵥ _ = _
  funext x
  by_cases hx : x = i <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hx]

theorem gEl_single_mem (hd : HasLevi (m := m) (κ := κ) R') (i0 j0 : Fin m) (hij : i0 ≠ j0)
    (h0 : ∀ k : κ, gEl M₀ (Pi.single k 1) (Pi.single i0 1) ∈ R') (k : κ) (a : Fin m) (c : K) :
    gEl M₀ (Pi.single k 1) (Pi.single a c) ∈ R' := by
  by_cases hc : c = 0
  · subst hc
    simpa [gEl_zero] using R'.one_mem
  have hA : gEl M₀ (Pi.single k 1) (Pi.single i0 c) ∈ R' := by
    have := gEl_smul_mem hd (Matrix.SpecialLinearGroup.diag2n hij c hc) (h0 k)
    rwa [dg_mulVec hij c hc] at this
  by_cases ha : a = i0
  · subst ha; exact hA
  · -- first `e₀ + c' e_a`
    have h1 : gEl M₀ (Pi.single k 1) (Pi.single i0 1 + Pi.single a c) ∈ R' := by
      have := gEl_smul_mem hd (Matrix.SpecialLinearGroup.transvection ha c) (h0 k)
      rw [tv_mulVec] at this
      convert this using 2
      funext x
      by_cases hx : x = i0
      · subst hx; simp [Pi.single_apply, ha]
      · by_cases hxa : x = a
        · subst hxa; simp [Pi.single_apply, hx]
        · simp [Pi.single_apply, hx, hxa]
    have h2 := gEl_smul_mem hd (Matrix.SpecialLinearGroup.transvection (Ne.symm ha) (-c⁻¹)) h1
    rw [tv_mulVec] at h2
    convert h2 using 2
    funext x
    by_cases hx : x = i0
    · subst hx; simp [Pi.single_apply, ha, Ne.symm ha, hc]
    · by_cases hxa : x = a
      · subst hxa; simp [Pi.single_apply, hx, ha]
      · simp [Pi.single_apply, hx, hxa]

theorem cross_vv (M₀ : Matrix κ κ K) (z z' : κ → K) (w w' : Fin m → K) :
    (Matrix.vecMulVec z' w')ᵀ * (M₀ + M₀ᵀ) * Matrix.vecMulVec z w =
      Matrix.vecMulVec w' (((z' ᵥ* (M₀ + M₀ᵀ)) ⬝ᵥ z) • w) := by
  rw [Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec]

theorem central_delta (M₀ : Matrix κ κ K) (p q : κ) (a b : Fin m) (s : K)
    (hsym : (M₀ + M₀ᵀ) q p = (M₀ + M₀ᵀ) p q) :
    (Matrix.vecMulVec (Pi.single q (1 : K)) (Pi.single b (1 : K)) : Matrix κ (Fin m) K)ᵀ *
        (M₀ + M₀ᵀ) * Matrix.vecMulVec (Pi.single p (1 : K)) (Pi.single a s) -
      (Matrix.vecMulVec (Pi.single p (1 : K)) (Pi.single a s) : Matrix κ (Fin m) K)ᵀ *
        (M₀ + M₀ᵀ) * Matrix.vecMulVec (Pi.single q (1 : K)) (Pi.single b (1 : K)) =
      Matrix.single b a ((M₀ + M₀ᵀ) p q * s) - Matrix.single a b ((M₀ + M₀ᵀ) p q * s) := by
  rw [cross_vv, cross_vv]
  ext x y
  simp [Matrix.vecMulVec_apply, Matrix.single_apply, Pi.single_apply, Matrix.vecMul, dotProduct, hsym]
  rw [add_comm (M₀ q p) (M₀ p q)]
  by_cases h1 : y = a <;> by_cases h2 : x = b <;> by_cases h3 : y = b <;> by_cases h4 : x = a <;>
    simp_all [eq_comm]

theorem comm_formula (M₀ : Matrix κ κ K) (T T' : Matrix (Fin m) (Fin m) K)
    (N N' : Matrix κ (Fin m) K) :
    ompGL M₀ (N'ᵀ * (M₀ + M₀ᵀ) * N - Nᵀ * (M₀ + M₀ᵀ) * N') 0 * (ompGL M₀ T' N' * ompGL M₀ T N) =
      ompGL M₀ T N * ompGL M₀ T' N' := by
  rw [ompGL_mul, ompGL_mul, ompGL_mul]
  congr 1
  · simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    abel
  · rw [zero_add, add_comm]

theorem central_mem (hd : HasLevi (m := m) (κ := κ) R') (i0 j0 : Fin m) (hij : i0 ≠ j0)
    (h0 : ∀ k : κ, gEl M₀ (Pi.single k 1) (Pi.single i0 1) ∈ R') (p q : κ)
    (hpq : (M₀ + M₀ᵀ) p q ≠ 0) (a b : Fin m) (t : K) :
    ompGL M₀ (Matrix.single a b t - Matrix.single b a t) 0 ∈ R' := by
  have hsym : (M₀ + M₀ᵀ) q p = (M₀ + M₀ᵀ) p q := by
    simp [Matrix.add_apply, add_comm]
  set s : K := -t / (M₀ + M₀ᵀ) p q with hs
  have hg := gEl_single_mem hd i0 j0 hij h0 p a s
  have hg' := gEl_single_mem hd i0 j0 hij h0 q b 1
  have key := comm_formula M₀ (-(Pi.single p (1 : K) ⬝ᵥ M₀ *ᵥ Pi.single p 1) •
      Matrix.vecMulVec (Pi.single a s) (Pi.single a s))
    (-(Pi.single q (1 : K) ⬝ᵥ M₀ *ᵥ Pi.single q 1) •
      Matrix.vecMulVec (Pi.single b (1 : K)) (Pi.single b 1))
    (Matrix.vecMulVec (Pi.single p (1 : K)) (Pi.single a s))
    (Matrix.vecMulVec (Pi.single q (1 : K)) (Pi.single b 1))
  rw [central_delta M₀ p q a b s hsym] at key
  have e : (Matrix.single b a ((M₀ + M₀ᵀ) p q * s) - Matrix.single a b ((M₀ + M₀ᵀ) p q * s) :
      Matrix (Fin m) (Fin m) K) = Matrix.single a b t - Matrix.single b a t := by
    have : (M₀ + M₀ᵀ) p q * s = -t := by rw [hs]; field_simp
    rw [this]
    ext x y
    by_cases h1 : a = x <;> by_cases h2 : b = y <;> by_cases h3 : b = x <;> by_cases h4 : a = y <;>
      simp_all [Matrix.single_apply]
  rw [e] at key
  have hmem : ompGL M₀ (Matrix.single a b t - Matrix.single b a t) 0 =
      (gEl M₀ (Pi.single p 1) (Pi.single a s) * gEl M₀ (Pi.single q 1) (Pi.single b 1)) *
        (gEl M₀ (Pi.single q 1) (Pi.single b 1) * gEl M₀ (Pi.single p 1) (Pi.single a s))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    exact key
  rw [hmem]
  exact R'.mul_mem (R'.mul_mem hg hg') (R'.inv_mem (R'.mul_mem hg' hg))

theorem alt_eq_sum (A : Matrix (Fin m) (Fin m) K) (h0 : ∀ i, A i i = 0)
    (h1 : ∀ i j, A i j = -A j i) :
    A = ∑ a, ∑ b, if a < b then (Matrix.single a b (A a b) - Matrix.single b a (A a b)) else 0 := by
  ext x y
  have hite : ∀ a b : Fin m, ((if a < b then (Matrix.single a b (A a b) - Matrix.single b a (A a b))
      else 0 : Matrix (Fin m) (Fin m) K)) x y =
      (if b = y then if a = x then if a < b then A a b else 0 else 0 else 0) -
      (if b = x then if a = y then if a < b then A a b else 0 else 0 else 0) := by
    intro a b
    by_cases h : a < b <;> simp [h, Matrix.single_apply, ite_and] <;>
      by_cases h1 : a = x <;> by_cases h2 : b = y <;> simp [h1, h2]
  simp only [Matrix.sum_apply, hite, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · simp [hxy, hxy.not_gt]
  · simp [h0]
  · simp [hxy, hxy.not_gt, h1 x y]

end Gen

theorem ompGL_zero_zero (M₀ : Matrix κ κ K) :
    ompGL M₀ (0 : Matrix (Fin m) (Fin m) K) (0 : Matrix κ (Fin m) K) = 1 := by
  apply Units.ext
  ext r c
  rcases r with (i | k) | j <;> rcases c with (i' | k') | j' <;>
    simp [omp_u, Matrix.one_apply]

theorem ompGL_add_zero (M₀ : Matrix κ κ K) (A B : Matrix (Fin m) (Fin m) K) :
    ompGL M₀ A 0 * ompGL M₀ B 0 = ompGL M₀ (A + B) (0 : Matrix κ (Fin m) K) := by
  rw [ompGL_mul]
  simp

/-- Alternating matrices from the validity condition with `N = 0`. -/
theorem alt_of_valid (M₀ : Matrix κ κ K) {A : Matrix (Fin m) (Fin m) K}
    (hv : OmValid M₀ A (0 : Matrix κ (Fin m) K)) :
    (∀ i, A i i = 0) ∧ ∀ i j, A i j = -A j i := by
  have key : ∀ y, (A *ᵥ y) ⬝ᵥ y = 0 := fun y => by simpa using hv y
  have hbil : ∀ i j : Fin m, ((A *ᵥ Pi.single j (1 : K)) ⬝ᵥ Pi.single i 1) = A i j := fun i j => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h0 : ∀ i, A i i = 0 := fun i => by
    have := key (Pi.single i 1)
    rwa [hbil] at this
  refine ⟨h0, fun i j => ?_⟩
  have := key (Pi.single i 1 + Pi.single j 1)
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hbil, hbil, hbil, hbil,
    h0, h0] at this
  linear_combination this

section Gen2

variable {M₀ : Matrix κ κ K} {R' : Subgroup (GL (OI m κ) K)}

/-- Central part of `R'`, as an additive subgroup of alternating-type matrices. -/
def centralD (M₀ : Matrix κ κ K) (R' : Subgroup (GL (OI m κ) K)) :
    AddSubgroup (Matrix (Fin m) (Fin m) K) where
  carrier := {A | ompGL M₀ A 0 ∈ R'}
  zero_mem' := by
    show ompGL M₀ 0 0 ∈ R'
    rw [ompGL_zero_zero]; exact R'.one_mem
  add_mem' := by
    intro A B hA hB
    show ompGL M₀ (A + B) 0 ∈ R'
    rw [← ompGL_add_zero]; exact R'.mul_mem hA hB
  neg_mem' := by
    intro A hA
    show ompGL M₀ (-A) 0 ∈ R'
    have : ompGL M₀ (-A) (0 : Matrix κ (Fin m) K) = (ompGL M₀ A 0)⁻¹ := by
      refine (inv_eq_of_mul_eq_one_right ?_).symm
      rw [ompGL_add_zero, add_neg_cancel, ompGL_zero_zero]
    rw [this]; exact R'.inv_mem hA

theorem alt_mem (hgen : ∀ a b : Fin m, ∀ t : K,
      ompGL M₀ (Matrix.single a b t - Matrix.single b a t) 0 ∈ R')
    {A : Matrix (Fin m) (Fin m) K} (h0 : ∀ i, A i i = 0) (h1 : ∀ i j, A i j = -A j i) :
    ompGL M₀ A 0 ∈ R' := by
  have : A ∈ centralD M₀ R' := by
    rw [alt_eq_sum A h0 h1]
    refine AddSubgroup.sum_mem _ fun a _ => AddSubgroup.sum_mem _ fun b _ => ?_
    split_ifs
    · exact hgen a b _
    · exact zero_mem _
  exact this

theorem Nmat_mul {u v : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (hv : v ∈ Rp m M₀) :
    Nmat ((u * v : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) =
      Nmat (u : Matrix (OI m κ) (OI m κ) K) + Nmat (v : Matrix (OI m κ) (OI m κ) K) := by
  rw [Units.val_mul, Rp_repr hu, Rp_repr hv, omp_u_mul, Nmat_omp_u, Nmat_omp_u, Nmat_omp_u]

theorem Nmat_one : Nmat (1 : Matrix (OI m κ) (OI m κ) K) = 0 := by
  ext k j; simp [Nmat, Matrix.one_apply]

/-- The `N`-parts of elements of `R' ∩ Rp`. -/
def nmatD (M₀ : Matrix κ κ K) (R' : Subgroup (GL (OI m κ) K)) :
    AddSubgroup (Matrix κ (Fin m) K) where
  carrier := {N | ∃ v ∈ R', v ∈ Rp m M₀ ∧ Nmat (v : Matrix (OI m κ) (OI m κ) K) = N}
  zero_mem' := ⟨1, R'.one_mem, (Rp m M₀).one_mem, Nmat_one⟩
  add_mem' := by
    rintro _ _ ⟨v, hv, hvR, rfl⟩ ⟨w, hw, hwR, rfl⟩
    exact ⟨v * w, R'.mul_mem hv hw, (Rp m M₀).mul_mem hvR hwR, Nmat_mul hvR hwR⟩
  neg_mem' := by
    rintro _ ⟨v, hv, hvR, rfl⟩
    refine ⟨v⁻¹, R'.inv_mem hv, (Rp m M₀).inv_mem hvR, ?_⟩
    have := Nmat_mul hvR ((Rp m M₀).inv_mem hvR)
    rw [mul_inv_cancel, Units.val_one, Nmat_one] at this
    exact eq_neg_of_add_eq_zero_right this.symm

end Gen2

/-- **Generation of the unipotent radical.** -/
theorem Rp_le_of_gen {M₀ : Matrix κ κ K} {R' : Subgroup (GL (OI m κ) K)}
    (hd : HasLevi (m := m) (κ := κ) R') (i0 j0 : Fin m) (hij : i0 ≠ j0)
    (h0 : ∀ k : κ, gEl M₀ (Pi.single k 1) (Pi.single i0 1) ∈ R') (p q : κ)
    (hpq : (M₀ + M₀ᵀ) p q ≠ 0) : Rp m M₀ ≤ R' := by
  intro u hu
  have hgen := central_mem hd i0 j0 hij h0 p q hpq
  have hN : Nmat (u : Matrix (OI m κ) (OI m κ) K) ∈ nmatD M₀ R' := by
    rw [Matrix.matrix_eq_sum_single (Nmat (u : Matrix (OI m κ) (OI m κ) K))]
    refine AddSubgroup.sum_mem _ fun k _ => AddSubgroup.sum_mem _ fun j _ => ?_
    refine ⟨gEl M₀ (Pi.single k 1) (Pi.single j (Nmat (u : Matrix (OI m κ) (OI m κ) K) k j)),
      gEl_single_mem hd i0 j0 hij h0 k j _, gEl_mem _ _ _, ?_⟩
    simp only [gEl, ompGL_val, Nmat_omp_u]
    ext x y
    simp only [Matrix.vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
    by_cases h1 : x = k
    · subst h1
      by_cases h2 : y = j
      · subst h2; simp
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  obtain ⟨v, hvR', hvR, hvN⟩ := hN
  have hu' := Rp_eq_ompGL hu
  have hv' := Rp_eq_ompGL hvR
  rw [hvN] at hv'
  set Tu := Tmat (u : Matrix (OI m κ) (OI m κ) K)
  set Tv := Tmat (v : Matrix (OI m κ) (OI m κ) K)
  set Nu := Nmat (u : Matrix (OI m κ) (OI m κ) K)
  have hvu := Rp_valid hu
  have hvv := Rp_valid hvR
  rw [hvN] at hvv
  have hvalid : OmValid M₀ (Tu - Tv) (0 : Matrix κ (Fin m) K) := by
    intro y
    have h1 := hvu y
    have h2 := hvv y
    simp only [Matrix.sub_mulVec, sub_dotProduct, Matrix.zero_mulVec, zero_dotProduct, add_zero]
    linear_combination h1 - h2
  obtain ⟨ha0, ha1⟩ := alt_of_valid M₀ hvalid
  have hc := alt_mem hgen ha0 ha1
  have : u = ompGL M₀ (Tu - Tv) 0 * v := by
    rw [hu', hv', ompGL_mul]
    congr 2
    · simp
    · simp
  rw [this]
  exact R'.mul_mem hc hvR'

end NikolovSegal.TwoGen.OmBdd
