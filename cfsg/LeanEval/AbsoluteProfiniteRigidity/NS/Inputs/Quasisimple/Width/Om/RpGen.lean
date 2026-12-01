module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Param
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Radical
public import CFSG.HardMathSupport.Meierfrankenfeld.LieOdd.LnOrbit

/-!
# Explicit unipotent elements `omp_u` as elements of `GL`, and their algebra (node `tg-omgen`)

`ompGL M₀ T N` is the element `[[1, -NᵀB, T],[0,1,N],[0,0,1]]` of `GL`; we compute products,
conjugation by `dMat a`, and show that every element of `Rp` is of this form.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open Matrix

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem omp_matrix_ext {M M' : Matrix (OI m κ) (OI m κ) K} (h : ∀ v, M *ᵥ v = M' *ᵥ v) :
    M = M' := by
  classical
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem omp_u_det (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K) :
    (omp_u M₀ T N).det ≠ 0 := by
  simp [omp_u, Matrix.det_fromBlocks_zero₂₁]

/-- `omp_u` as an element of `GL`. -/
@[expose] noncomputable def ompGL (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K)
    (N : Matrix κ (Fin m) K) : GL (OI m κ) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (omp_u M₀ T N) (omp_u_det M₀ T N)

theorem ompGL_val (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K) :
    ((ompGL M₀ T N : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) = omp_u M₀ T N := rfl

theorem omp_u_mul (M₀ : Matrix κ κ K) (T T' : Matrix (Fin m) (Fin m) K)
    (N N' : Matrix κ (Fin m) K) :
    omp_u M₀ T N * omp_u M₀ T' N' =
      omp_u M₀ (T + T' + (-(Nᵀ * (M₀ + M₀ᵀ))) * N') (N + N') := by
  apply omp_matrix_ext
  intro v
  rw [← Matrix.mulVec_mulVec, omp_u_mulVec, omp_u_mulVec, omp_u_mulVec]
  refine omp_ext ?_ ?_ ?_
  · simp only [omp_vx_ins, omp_vz_ins, omp_vy_ins, Matrix.mulVec_add, Matrix.add_mulVec,
      Matrix.transpose_add, Matrix.add_mul, neg_add, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    abel
  · simp only [omp_vx_ins, omp_vz_ins, omp_vy_ins, Matrix.add_mulVec]
    abel
  · simp

theorem ompGL_mul (M₀ : Matrix κ κ K) (T T' : Matrix (Fin m) (Fin m) K)
    (N N' : Matrix κ (Fin m) K) :
    ompGL M₀ T N * ompGL M₀ T' N' =
      ompGL M₀ (T + T' + (-(Nᵀ * (M₀ + M₀ᵀ))) * N') (N + N') :=
  Units.ext (omp_u_mul M₀ T T' N N')

theorem omp_u_zero (M₀ : Matrix κ κ K) : omp_u M₀ (0 : Matrix (Fin m) (Fin m) K)
    (0 : Matrix κ (Fin m) K) = 1 := by
  apply omp_matrix_ext
  intro v
  rw [omp_u_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, neg_zero, Matrix.zero_mulVec, add_zero,
    Matrix.one_mulVec]
  exact (omp_eta v).symm

theorem ompGL_zero (M₀ : Matrix κ κ K) : ompGL M₀ (0 : Matrix (Fin m) (Fin m) K)
    (0 : Matrix κ (Fin m) K) = 1 :=
  Units.ext (omp_u_zero M₀)

/-- Conjugation by `dMat a`. -/
theorem dMat_conj_ompGL (M₀ : Matrix κ κ K) (a : GL (Fin m) K) (T : Matrix (Fin m) (Fin m) K)
    (N : Matrix κ (Fin m) K) :
    dMat m κ a * ompGL M₀ T N * (dMat m κ a)⁻¹ =
      ompGL M₀ ((a : Matrix (Fin m) (Fin m) K) * T * (a : Matrix (Fin m) (Fin m) K)ᵀ)
        (N * (a : Matrix (Fin m) (Fin m) K)ᵀ) := by
  apply Units.ext
  apply omp_matrix_ext
  intro v
  have h1 : ((a : Matrix (Fin m) (Fin m) K)) * ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
      = 1 := Units.mul_inv a
  have h2 : ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (a : Matrix (Fin m) (Fin m) K)
      = 1 := Units.inv_mul a
  rw [dMat_inv, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ompGL_val]
  have hv : ((dMat m κ a⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ v =
      omp_ins (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ vx v) (vz v)
        ((a : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ vy v) := by
    refine omp_ext ?_ ?_ ?_
    · rw [dMat_mulVec_x]; rfl
    · rw [dMat_mulVec_z]; rfl
    · rw [dMat_mulVec_y]; simp
  rw [hv, omp_u_mulVec, ompGL_val, omp_u_mulVec]
  refine omp_ext ?_ ?_ ?_
  · rw [dMat_mulVec_x]
    simp only [omp_vx_ins, omp_vz_ins, omp_vy_ins, Matrix.mulVec_add, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.transpose_mul,
      Matrix.mul_assoc, h1, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    simp [Matrix.mul_assoc, Matrix.mulVec_mulVec, h1, h2]
  · rw [dMat_mulVec_z]
    simp [Matrix.mulVec_mulVec]
  · rw [dMat_mulVec_y]
    simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h2]


theorem ompGL_mem_Rp (M₀ : Matrix κ κ K) (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K)
    (hT : ∀ y, (T *ᵥ y) ⬝ᵥ y + (N *ᵥ y) ⬝ᵥ (M₀ *ᵥ (N *ᵥ y)) = 0) : ompGL M₀ T N ∈ Rp m M₀ := by
  obtain ⟨u, hu, huc⟩ := omp_u_mem M₀ T N hT
  have : u = ompGL M₀ T N := Units.ext huc
  rwa [← this]

/-- Every element of `Rp` is of the form `ompGL M₀ T N`. -/
theorem Rp_eq_ompGL (M₀ : Matrix κ κ K) {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) :
    ∃ (T : Matrix (Fin m) (Fin m) K) (N : Matrix κ (Fin m) K),
      u = ompGL M₀ T N ∧ ∀ y, (T *ᵥ y) ⬝ᵥ y + (N *ᵥ y) ⬝ᵥ (M₀ *ᵥ (N *ᵥ y)) = 0 := by
  classical
  set U : Matrix (OI m κ) (OI m κ) K := (u : Matrix (OI m κ) (OI m κ) K) with hU
  have hu2 : ∀ i j, rk j ≤ rk i → U i j = (1 : Matrix (OI m κ) (OI m κ) K) i j := hu.2
  let T : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => U (.inl (.inl i)) (.inr j)
  let N : Matrix κ (Fin m) K := Matrix.of fun k j => U (.inl (.inr k)) (.inr j)
  have hc : ∀ c, U *ᵥ Pi.single c 1 = fun r => U r c := by
    intro c; ext r; simp [Matrix.mulVec_single]
  have hA : ∀ i k, U (.inl (.inl i)) (.inl (.inr k)) = -((Nᵀ * (M₀ + M₀ᵀ)) i k) := by
    intro i k
    have hP := omp_Pf_inv M₀ hu.1 (Pi.single (.inl (.inr k) : OI m κ) 1) (Pi.single (.inr i) 1)
    rw [← hU, hc, hc] at hP
    have e1 : ∀ r, U (.inr r) (.inl (.inr k)) = 0 := fun r => by
      rw [hu2 _ _ (by simp [rk])]; simp
    have e2 : ∀ r s, U (.inl (.inr r)) (.inl (.inr s)) = if r = s then 1 else 0 := fun r s => by
      rw [hu2 _ _ (by simp [rk])]; simp [Matrix.one_apply]
    have e3 : ∀ r, U (.inr r) (.inr i) = if r = i then 1 else 0 := fun r => by
      rw [hu2 _ _ (by simp [rk])]; simp [Matrix.one_apply]
    have e4 : ∀ r, U (.inl (.inl r)) (.inl (.inr k)) = U (.inl (.inl r)) (.inl (.inr k)) := fun _ => rfl
    simp only [Pf, vx, vy, vz, e1, e2, e3, dotProduct, Matrix.mulVec, Pi.single_apply] at hP
    simp [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply] at hP ⊢
    have hs : ∑ j, N j i * (M₀ j k + M₀ k j) =
        ∑ j, (M₀ k j + M₀ j k) * U (.inl (.inr j)) (.inr i) :=
      Finset.sum_congr rfl (fun j _ => by simp only [N, Matrix.of_apply]; ring)
    rw [hs]; linear_combination hP
  have hEq : U = omp_u M₀ T N := by
    ext r c
    by_cases h : rk c ≤ rk r
    · rw [hu2 _ _ h]
      rcases r with (i | k) | i <;> rcases c with (j | l) | j <;>
        simp_all [omp_u, Matrix.fromBlocks, Matrix.one_apply, rk]
    · rcases r with (i | k) | i <;> rcases c with (j | l) | j <;> simp [rk] at h <;>
        simp [omp_u, Matrix.fromBlocks, hA, T, N]
  refine ⟨T, N, Units.ext hEq, fun y => ?_⟩
  have := hu.1 (omp_ins 0 0 y)
  rw [← hU, hEq, omp_u_mulVec] at this
  simpa [Qf] using this

theorem ompGL_inj {M₀ : Matrix κ κ K} {T T' : Matrix (Fin m) (Fin m) K} {N N' : Matrix κ (Fin m) K}
    (h : ompGL M₀ T N = ompGL M₀ T' N') : T = T' ∧ N = N' := by
  have h' := congrArg (fun g : GL (OI m κ) K => (g : Matrix (OI m κ) (OI m κ) K)) h
  simp only [ompGL_val] at h'
  constructor
  · ext i j
    have := congrFun (congrFun h' (.inl (.inl i))) (.inr j)
    simpa [omp_u, Matrix.fromBlocks] using this
  · ext k j
    have := congrFun (congrFun h' (.inl (.inr k))) (.inr j)
    simpa [omp_u, Matrix.fromBlocks] using this

/-- The commutator of two `ompGL` elements is a pure `T`-block element. -/
theorem ompGL_comm (M₀ : Matrix κ κ K) (T1 T2 : Matrix (Fin m) (Fin m) K)
    (N1 N2 : Matrix κ (Fin m) K) :
    ompGL M₀ T1 N1 * ompGL M₀ T2 N2 * (ompGL M₀ T2 N2 * ompGL M₀ T1 N1)⁻¹ =
      ompGL M₀ ((-(N1ᵀ * (M₀ + M₀ᵀ))) * N2 - (-(N2ᵀ * (M₀ + M₀ᵀ))) * N1) 0 := by
  rw [mul_inv_eq_iff_eq_mul, ompGL_mul, ompGL_mul, ompGL_mul]
  congr 1
  · simp only [Matrix.transpose_zero, Matrix.zero_mul, neg_zero, Matrix.zero_mul, add_zero]
    abel
  · simp [add_comm]

theorem vecMulVec_mul_transpose (z : κ → K) (w : Fin m → K) (a : Matrix (Fin m) (Fin m) K) :
    Matrix.vecMulVec z w * aᵀ = Matrix.vecMulVec z (a *ᵥ w) := by
  ext k j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

section Roots

variable (M₀ : Matrix (Fin 2) (Fin 2) K)

/-- Conjugating a root element by `d(SL_m)` moves the vector. -/
theorem root_mem (hm : 2 ≤ m) (i0 : Fin m) (H : Subgroup (GL (OI m (Fin 2)) K))
    (hD : ∀ a : Matrix.SpecialLinearGroup (Fin m) K,
      dMat m (Fin 2) (Matrix.SpecialLinearGroup.toGL a) ∈ H)
    (z : Fin 2 → K) (T0 : Matrix (Fin m) (Fin m) K)
    (hx : ompGL M₀ T0 (Matrix.vecMulVec z (Pi.single i0 1)) ∈ H)
    (hR : ompGL M₀ T0 (Matrix.vecMulVec z (Pi.single i0 1)) ∈ Rp m M₀) (w : Fin m → K) :
    ∃ T, ompGL M₀ T (Matrix.vecMulVec z w) ∈ H ∧ ompGL M₀ T (Matrix.vecMulVec z w) ∈ Rp m M₀ := by
  by_cases hw : w = 0
  · subst hw
    have h0 : Matrix.vecMulVec z (0 : Fin m → K) = 0 := by ext; simp [Matrix.vecMulVec]
    rw [h0]
    refine ⟨0, ?_, ?_⟩ <;> rw [ompGL_zero] <;> exact one_mem _
  · have he : (Pi.single i0 (1 : K) : Fin m → K) ≠ 0 := by
      intro h; have := congrFun h i0; simp at this
    obtain ⟨a, ha⟩ := CFSG.HardMathSupport.Meierfrankenfeld.LieOdd.exists_SL_mulVec_eq hm he hw
    have key : ompGL M₀ ((a : Matrix (Fin m) (Fin m) K) * T0 * (a : Matrix (Fin m) (Fin m) K)ᵀ)
        (Matrix.vecMulVec z w) = dMat m (Fin 2) (Matrix.SpecialLinearGroup.toGL a) *
          ompGL M₀ T0 (Matrix.vecMulVec z (Pi.single i0 1)) *
          (dMat m (Fin 2) (Matrix.SpecialLinearGroup.toGL a))⁻¹ := by
      rw [dMat_conj_ompGL]
      simp [vecMulVec_mul_transpose, ha]
    refine ⟨(a : Matrix (Fin m) (Fin m) K) * T0 * (a : Matrix (Fin m) (Fin m) K)ᵀ, ?_, ?_⟩
    · rw [key]
      exact H.mul_mem (H.mul_mem (hD a) hx) (H.inv_mem (hD a))
    · rw [key]
      exact Lg_conj_Rp M₀ (dMat_mem_Lg M₀ _) hR

theorem comm_formula (z1 z2 : Fin 2 → K) (v1 v2 : Fin m → K) :
    (-((Matrix.vecMulVec z1 v1)ᵀ * (M₀ + M₀ᵀ))) * Matrix.vecMulVec z2 v2 -
      (-((Matrix.vecMulVec z2 v2)ᵀ * (M₀ + M₀ᵀ))) * Matrix.vecMulVec z1 v1 =
    -((z1 ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ z2)) • (Matrix.vecMulVec v1 v2 - Matrix.vecMulVec v2 v1)) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, dotProduct,
    Matrix.mulVec]
  ring

theorem wedge_eq (b t : K) (hb : b ≠ 0) (i j : Fin m) :
    -(b • (Matrix.vecMulVec ((-t / b) • (Pi.single i 1 : Fin m → K)) (Pi.single j 1) -
      Matrix.vecMulVec (Pi.single j 1) ((-t / b) • (Pi.single i 1 : Fin m → K)))) =
    t • (Matrix.single i j (1 : K) - Matrix.single j i (1 : K)) := by
  classical
  have hs : ∀ i j : Fin m, Matrix.vecMulVec (Pi.single i (1 : K)) (Pi.single j (1 : K)) =
      Matrix.single i j (1 : K) := by
    intro i j
    ext k l
    simp [Matrix.vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
    by_cases h1 : k = i <;> by_cases h2 : l = j <;> simp [h1, h2, Ne.symm]
    all_goals (first | (intro h; exact h2 h.symm) | (intro h; exact h1 h.symm))
  rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, hs, hs, ← smul_sub, smul_smul]
  have : -(b * (-t / b)) = t := by field_simp
  rw [← neg_smul, this]

theorem alt_gen (H : Subgroup (GL (OI m (Fin 2)) K))
    (z1 z2 : Fin 2 → K) (hb : z1 ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ z2) ≠ 0)
    (h1 : ∀ w, ∃ T, ompGL M₀ T (Matrix.vecMulVec z1 w) ∈ H)
    (h2 : ∀ w, ∃ T, ompGL M₀ T (Matrix.vecMulVec z2 w) ∈ H) (i j : Fin m) (t : K) :
    ompGL M₀ (t • (Matrix.single i j (1 : K) - Matrix.single j i (1 : K))) 0 ∈ H := by
  classical
  set b := z1 ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ z2) with hbdef
  obtain ⟨T1, hg1⟩ := h1 ((-t / b) • Pi.single i 1)
  obtain ⟨T2, hg2⟩ := h2 (Pi.single j 1)
  have := H.mul_mem (H.mul_mem hg1 hg2) (H.inv_mem (H.mul_mem hg2 hg1))
  rw [ompGL_comm, comm_formula, ← hbdef, wedge_eq b t hb] at this
  exact this

theorem alt_mem (H : Subgroup (GL (OI m (Fin 2)) K))
    (z1 z2 : Fin 2 → K) (hb : z1 ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ z2) ≠ 0)
    (h1 : ∀ w, ∃ T, ompGL M₀ T (Matrix.vecMulVec z1 w) ∈ H)
    (h2 : ∀ w, ∃ T, ompGL M₀ T (Matrix.vecMulVec z2 w) ∈ H)
    (S : Matrix (Fin m) (Fin m) K) (hS : ∀ i j, S j i = -S i j) (hd : ∀ i, S i i = 0) :
    ompGL M₀ S 0 ∈ H := by
  classical
  let AS : AddSubgroup (Matrix (Fin m) (Fin m) K) :=
    { carrier := {S | ompGL M₀ S 0 ∈ H}
      add_mem' := fun {S S'} hS hS' => by
        have := H.mul_mem hS hS'
        rw [ompGL_mul] at this
        simpa using this
      zero_mem' := by
        show ompGL M₀ 0 0 ∈ H
        rw [ompGL_zero]; exact one_mem _
      neg_mem' := fun {S} hS => by
        have h := H.inv_mem hS
        have : (ompGL M₀ S 0)⁻¹ = ompGL M₀ (-S) 0 := by
          rw [inv_eq_iff_mul_eq_one, ompGL_mul]
          simp [ompGL_zero]
        show ompGL M₀ (-S) 0 ∈ H
        rwa [this] at h }
  have hsum : S = ∑ i, ∑ j, if i < j then
      S i j • (Matrix.single i j (1 : K) - Matrix.single j i (1 : K)) else 0 := by
    ext k l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply]
    have c1 : ∀ k l : Fin m, (∑ i, ∑ j, if i < j then S i j * (if i = k ∧ j = l then (1 : K) else 0)
        else 0) = if k < l then S k l else 0 := by
      intro k l
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l]
        · by_cases h : k < l <;> simp [h]
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi; simp [hi]
      · simp
    have c2 : ∀ k l : Fin m, (∑ i, ∑ j, if i < j then S i j * (if j = k ∧ i = l then (1 : K) else 0)
        else 0) = if l < k then S l k else 0 := by
      intro k l
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single k]
        · by_cases h : l < k <;> simp [h]
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi; simp [hi]
      · simp
    have e : ∀ i j, (if i < j then S i j • (Matrix.single i j (1 : K) - Matrix.single j i (1 : K))
        else 0) k l = (if i < j then S i j * (if i = k ∧ j = l then (1 : K) else 0) else 0) -
        (if i < j then S i j * (if j = k ∧ i = l then (1 : K) else 0) else 0) := by
      intro i j
      by_cases h : i < j <;> simp [h, Matrix.single_apply, mul_sub]
    simp only [e, Finset.sum_sub_distrib, c1, c2]
    rcases lt_trichotomy k l with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h; simp [hd]
    · simp [h, not_lt.2 h.le, hS k l]
  show S ∈ AS
  rw [hsum]
  refine AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.sum_mem _ (fun j _ => ?_))
  split_ifs
  · exact alt_gen M₀ H z1 z2 hb h1 h2 i j (S i j)
  · exact zero_mem _

theorem alt_of_quad (T : Matrix (Fin m) (Fin m) K) (h : ∀ y, (T *ᵥ y) ⬝ᵥ y = 0) :
    (∀ i, T i i = 0) ∧ ∀ i j, T j i = -T i j := by
  classical
  have hi : ∀ i, T i i = 0 := by
    intro i
    have := h (Pi.single i 1)
    simpa [Matrix.mulVec_single, dotProduct_single] using this
  refine ⟨hi, fun i j => ?_⟩
  have := h (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single,
    dotProduct_single] at this
  simp at this
  have h1 := hi i
  have h2 := hi j
  linear_combination this - h1 - h2

/-- **Generation of `Rp` from two root elements and `d(SL_m)`** (abstract form). -/
theorem Rp_le_of_roots (hm : 2 ≤ m) (i0 : Fin m) (H : Subgroup (GL (OI m (Fin 2)) K))
    (hD : ∀ a : Matrix.SpecialLinearGroup (Fin m) K,
      dMat m (Fin 2) (Matrix.SpecialLinearGroup.toGL a) ∈ H)
    (z1 z2 : Fin 2 → K) (hb : z1 ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ z2) ≠ 0)
    (hz : ∀ c : Fin 2 → K, ∃ α β : K, c = α • z1 + β • z2)
    (T1 T2 : Matrix (Fin m) (Fin m) K)
    (hx1 : ompGL M₀ T1 (Matrix.vecMulVec z1 (Pi.single i0 1)) ∈ H)
    (hx2 : ompGL M₀ T2 (Matrix.vecMulVec z2 (Pi.single i0 1)) ∈ H)
    (hR1 : ompGL M₀ T1 (Matrix.vecMulVec z1 (Pi.single i0 1)) ∈ Rp m M₀)
    (hR2 : ompGL M₀ T2 (Matrix.vecMulVec z2 (Pi.single i0 1)) ∈ Rp m M₀) :
    Rp m M₀ ≤ H := by
  classical
  have r1 := root_mem M₀ hm i0 H hD z1 T1 hx1 hR1
  have r2 := root_mem M₀ hm i0 H hD z2 T2 hx2 hR2
  intro u hu
  obtain ⟨T, N, rfl, -⟩ := Rp_eq_ompGL M₀ hu
  choose α β hαβ using fun j => hz (fun k => N k j)
  have hN : N = Matrix.vecMulVec z1 α + Matrix.vecMulVec z2 β := by
    ext k j
    have := congrFun (hαβ j) k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simp [Matrix.vecMulVec_apply, this]
    ring
  obtain ⟨Ta, hHa, hRa⟩ := r1 α
  obtain ⟨Tb, hHb, hRb⟩ := r2 β
  set g := ompGL M₀ Ta (Matrix.vecMulVec z1 α) * ompGL M₀ Tb (Matrix.vecMulVec z2 β) with hg
  have gH : g ∈ H := H.mul_mem hHa hHb
  have gR : g ∈ Rp m M₀ := (Rp m M₀).mul_mem hRa hRb
  obtain ⟨T', N', hu', hT'⟩ := Rp_eq_ompGL M₀ ((Rp m M₀).mul_mem hu ((Rp m M₀).inv_mem gR))
  have hu'' := mul_inv_eq_iff_eq_mul.1 hu'
  rw [hg, ompGL_mul, ompGL_mul, ← hN] at hu''
  obtain ⟨-, hNN⟩ := ompGL_inj hu''
  have hN' : N' = 0 := by
    have : N' + N = 0 + N := by rw [← hNN]; simp [add_comm]
    exact add_right_cancel this
  subst hN'
  have halt := alt_of_quad T' (fun y => by simpa using hT' y)
  have hT'H := alt_mem M₀ H z1 z2 hb (fun w => ⟨_, (r1 w).choose_spec.1⟩)
    (fun w => ⟨_, (r2 w).choose_spec.1⟩) T' (fun i j => halt.2 i j) halt.1
  rw [mul_inv_eq_iff_eq_mul] at hu'
  rw [hu']
  exact H.mul_mem hT'H gH

end Roots

/-- The standard root element with `N = z ⊗ e_{i0}ᵀ` lies in `Rp`. -/
theorem root_hT (M₀ : Matrix κ κ K) (i0 : Fin m) (z : κ → K) (y : Fin m → K) :
    ((-(z ⬝ᵥ (M₀ *ᵥ z)) • Matrix.single i0 i0 (1 : K)) *ᵥ y) ⬝ᵥ y +
      (Matrix.vecMulVec z (Pi.single i0 1) *ᵥ y) ⬝ᵥ
        (M₀ *ᵥ (Matrix.vecMulVec z (Pi.single i0 1) *ᵥ y)) = 0 := by
  classical
  have e : Matrix.vecMulVec z (Pi.single i0 (1 : K)) *ᵥ y = y i0 • z := by
    ext k
    simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  have e2 : ((-(z ⬝ᵥ (M₀ *ᵥ z)) • Matrix.single i0 i0 (1 : K)) *ᵥ y) ⬝ᵥ y =
      -(z ⬝ᵥ (M₀ *ᵥ z)) * (y i0 * y i0) := by
    generalize (z ⬝ᵥ (M₀ *ᵥ z)) = c
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply, ite_and, Finset.sum_mul, mul_assoc]
  rw [e, e2]
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem ompGL_root_mem (M₀ : Matrix κ κ K) (i0 : Fin m) (z : κ → K) :
    ompGL M₀ (-(z ⬝ᵥ (M₀ *ᵥ z)) • Matrix.single i0 i0 (1 : K))
      (Matrix.vecMulVec z (Pi.single i0 1)) ∈ Rp m M₀ :=
  ompGL_mem_Rp M₀ _ _ (root_hT M₀ i0 z)

end NikolovSegal.Quasisimple.Width.Om
