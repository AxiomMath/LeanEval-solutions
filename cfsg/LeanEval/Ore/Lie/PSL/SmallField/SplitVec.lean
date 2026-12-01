module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitBasis
public import LeanEval.Ore.Lie.PSL.SmallField.RegGood
public import LeanEval.Ore.Lie.PSL.SmallField.RegBlk

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix Module

universe u

variable {K : Type u} [Field K]

section basis

variable {n : ℕ} (B : Basis (Fin n) K (Fin n → K))

theorem toMatrix_mulVec_eq (v : Fin n → K) :
    (B.toMatrix (Pi.basisFun K (Fin n))) *ᵥ v = fun i => B.repr v i := by
  have := Basis.toMatrix_mulVec_repr (Pi.basisFun K (Fin n)) B v
  convert this using 2
  ext i
  simp [Pi.basisFun_repr]

theorem toMatrix_mulVec_eq' (y : Fin n → K) :
    ((Pi.basisFun K (Fin n)).toMatrix B) *ᵥ y = ∑ j, y j • B j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Basis.toMatrix_apply, Pi.basisFun_repr, mul_comm]

end basis

theorem det_rblk_upper {m : ℕ} (r : Fin m → K) (D : Matrix (Fin m) (Fin m) K) :
    (rblk (1 : K) r 0 D).det = D.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have : ∀ i : Fin m, (-1 : K) ^ (i.succ : ℕ) * rblk (1 : K) r 0 D i.succ 0 *
      ((rblk (1 : K) r 0 D).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    intro i; simp
  simp only [this, Finset.sum_const_zero, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, rblk_zero_zero]
  congr 1

theorem det_rblk_lower {m : ℕ} (c : Fin m → K) :
    (rblk (1 : K) 0 c (1 : Matrix (Fin m) (Fin m) K)).det = 1 := by
  set N : Matrix (Fin (m + 1)) (Fin (m + 1)) K := rblk (1 : K) 0 c (1 : Matrix (Fin m) (Fin m) K)
    with hN
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : ∀ j : Fin m, N 0 j.succ = 0 := fun j => by simp [hN]
  have hsub : N.submatrix Fin.succ (Fin.succAbove 0) = 1 := by
    ext i j
    simp [hN, Matrix.one_apply, Fin.succAbove_zero]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul]
  have h00 : N 0 0 = 1 := by simp [hN]
  rw [h00, hsub]; simp

theorem det_rblk {m : ℕ} (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K) :
    (rblk (1 : K) r c (D + vecMulVec c r)).det = D.det := by
  have : rblk (1 : K) r c (D + vecMulVec c r) = rblk 1 0 c 1 * rblk 1 r 0 D := by
    rw [rblk_mul]
    refine rblk_congr (by simp) (by funext j; simp) (by funext i; simp) ?_
    ext i j
    simp [vecMulVec_apply, add_comm]
  rw [this, Matrix.det_mul, det_rblk_lower, one_mul, det_rblk_upper]

/-- the map `x ↦ M x - l(M x) • (u + M u)` (with `M = A - 1`) controlling the Schur complement -/
@[expose] def dlt {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (u l x : Fin n → K) : Fin n → K :=
  (A - 1) *ᵥ x - (l ⬝ᵥ ((A - 1) *ᵥ x)) • (u + (A - 1) *ᵥ u)

theorem coordL {k : ℕ} (B : Basis (Fin (k + 2)) K (Fin (k + 2) → K)) (u l : Fin (k + 2) → K)
    (hB0 : B 0 = u) (hBl : ∀ i : Fin (k + 1), l ⬝ᵥ B i.succ = 0) (hlu : l ⬝ᵥ u = 1)
    (x : Fin (k + 2) → K) : B.repr x 0 = l ⬝ᵥ x := by
  subst hB0
  have key : ∀ x, B.repr x 0 = l ⬝ᵥ x := by
    have h : (Finsupp.lapply (0 : Fin (k + 2))).comp B.repr.toLinearMap = dotFun l := by
      apply B.ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [dotFun_apply, hlu]
      · simp [dotFun_apply, hBl]
    intro x
    have := congrArg (fun f => f x) h
    simpa [dotFun_apply] using this
  exact key x

theorem split_of_vec [Fintype K] (hK : Fintype.card K = 2) (k : ℕ)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hdet : IsUnit A.det)
    (c0 r0 u l : Fin (k + 2) → K)
    (hlu : l ⬝ᵥ u = 1) (hru : r0 ⬝ᵥ u = 1) (hlc : l ⬝ᵥ c0 = 1)
    (ha : (A - 1) *ᵥ u ≠ 0) (hla : l ⬝ᵥ ((A - 1) *ᵥ u) = 0)
    (hV2 : ∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0)
    (hV3 : (∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧ dlt A u l x1 ≠ 0 ∧ dlt A u l x2 ≠ 0 ∧
        dlt A u l x1 ≠ dlt A u l x2) ∨ (k = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dlt A u l x = 0)) :
    ∃ (T Ti : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (r c : Fin (k + 1) → K)
      (D' : Matrix (Fin (k + 1)) (Fin (k + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ Good D' := by
  obtain ⟨B, hB0, hBl⟩ := exists_basis_cons k u l hlu
  have hcoord := coordL B u l hB0 hBl hlu
  set e := Pi.basisFun K (Fin (k + 2)) with he
  set Ti := e.toMatrix B with hTi
  set Tm := B.toMatrix e with hTm
  have h1 : Ti * Tm = 1 := Basis.toMatrix_mul_toMatrix_flip e B
  have h2 : Tm * Ti = 1 := Basis.toMatrix_mul_toMatrix_flip B e
  set Mat := Tm * A * Ti with hMat
  have hmatv : ∀ y, Mat *ᵥ y = fun i => B.repr (A *ᵥ ∑ j, y j • B j) i := by
    intro y
    rw [hMat, ← mulVec_mulVec, ← mulVec_mulVec, hTi, toMatrix_mulVec_eq', hTm, toMatrix_mulVec_eq]
  have hcol : ∀ i j, Mat i j = B.repr (A *ᵥ B j) i := by
    intro i j
    have := congrFun (hmatv (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  have hAu : A *ᵥ u = u + (A - 1) *ᵥ u := by
    rw [sub_mulVec, one_mulVec]; abel
  have h00 : Mat 0 0 = 1 := by
    rw [hcol, hB0, hcoord, hAu, dotProduct_add, hlu, hla, add_zero]
  have hrb : Mat = rblk 1 (fun j => Mat 0 j.succ) (fun i => Mat i.succ 0)
      (fun i j => Mat i.succ j.succ) := by
    have := eq_rblk Mat
    rwa [h00] at this
  set c : Fin (k + 1) → K := fun i => Mat i.succ 0 with hc
  set r : Fin (k + 1) → K := fun j => Mat 0 j.succ with hr
  set D1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K := fun i j => Mat i.succ j.succ with hD1
  have hu0 : B.repr u = Finsupp.single 0 1 := by rw [← hB0]; exact B.repr_self 0
  have hcvec : ∀ i, c i = B.repr ((A - 1) *ᵥ u) i.succ := by
    intro i
    rw [hc]; simp only
    rw [hcol, hB0, hAu, map_add, Finsupp.add_apply, hu0]
    simp [Finsupp.single_apply, Fin.succ_ne_zero]
  have hcne : c ≠ 0 := by
    intro h
    apply ha
    apply B.repr.injective
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hcoord, hla]
    · have := congrFun h j
      rw [hcvec] at this
      simpa using this
  -- coordinates of vectors of the hyperplane
  have hrepr : ∀ x, l ⬝ᵥ x = 0 → ∀ i : Fin (k + 2),
      B.repr x i = (Fin.cons (0 : K) (fun j : Fin (k + 1) => B.repr x j.succ) : Fin (k + 2) → K) i := by
    intro x hx i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hcoord, hx]
    · simp
  have hmatrepr : ∀ x : Fin (k + 2) → K, Mat *ᵥ (fun i => B.repr x i) = fun i => B.repr (A *ᵥ x) i := by
    intro x
    rw [hmatv]
    have : ∑ j, B.repr x j • B j = x := by
      have := B.sum_repr x
      simpa using this
    rw [this]
  have hsplit : ∀ x : Fin (k + 2) → K, l ⬝ᵥ x = 0 →
      (D1 *ᵥ (fun j : Fin (k + 1) => B.repr x j.succ)) =
        (fun i : Fin (k + 1) => B.repr (A *ᵥ x) i.succ) ∧
      (r ⬝ᵥ (fun j : Fin (k + 1) => B.repr x j.succ)) = B.repr (A *ᵥ x) 0 := by
    intro x hx
    have h := hmatrepr x
    have h' : Mat *ᵥ (Fin.cons (0 : K) (fun j : Fin (k + 1) => B.repr x j.succ)) =
        fun i => B.repr (A *ᵥ x) i := by
      rw [← h]; congr 1; funext i; exact (hrepr x hx i).symm
    constructor
    · funext i
      have := congrFun h' i.succ
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hD1] using this
    · have := congrFun h' 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hr, h00] using this
  have hlA : ∀ x, l ⬝ᵥ x = 0 → B.repr (A *ᵥ x) 0 = l ⬝ᵥ ((A - 1) *ᵥ x) := by
    intro x hx
    rw [hcoord, show A *ᵥ x = x + (A - 1) *ᵥ x by rw [sub_mulVec, one_mulVec]; abel,
      dotProduct_add, hx, zero_add]
  have hrne : r ≠ 0 := by
    intro h
    obtain ⟨x, hx0, hx1⟩ := hV2
    apply hx1
    have := (hsplit x hx0).2
    rw [h, zero_dotProduct, hlA x hx0] at this
    exact this.symm
  set D' : Matrix (Fin (k + 1)) (Fin (k + 1)) K := D1 - vecMulVec c r with hD'
  have hD'key : ∀ x, l ⬝ᵥ x = 0 →
      ((D' - 1) *ᵥ (fun j : Fin (k + 1) => B.repr x j.succ)) =
        (fun i : Fin (k + 1) => B.repr (dlt A u l x) i.succ) := by
    intro x hx
    obtain ⟨hs1, hs2⟩ := hsplit x hx
    funext i
    have e1 := congrFun hs1 i
    rw [hlA x hx] at hs2
    have hMx : (A - 1) *ᵥ x = A *ᵥ x - x := by rw [sub_mulVec, one_mulVec]
    rw [hD', sub_mulVec, sub_mulVec, vecMulVec_mulVec, hs2, one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul]
    rw [e1, dlt, hMx]
    simp only [map_sub, map_smul, map_add, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.add_apply]
    rw [hu0]
    simp [Finsupp.single_apply, Fin.succ_ne_zero]
    rw [hcvec i]
    ring
  have hMatD : Mat = rblk 1 r c (D' + vecMulVec c r) := by
    rw [hD', sub_add_cancel]; exact hrb
  have hdetMat : Mat.det = A.det := by
    rw [hMat, Matrix.det_mul, Matrix.det_mul]
    have : Tm.det * Ti.det = 1 := by rw [← Matrix.det_mul, h2, Matrix.det_one]
    calc Tm.det * A.det * Ti.det = (Tm.det * Ti.det) * A.det := by ring
      _ = A.det := by rw [this, one_mul]
  have hdetD : D'.det = A.det := by
    rw [← hdetMat, hMatD, det_rblk]
  -- vectors in the hyperplane give vectors of coordinates
  have hcoordinj : ∀ x x' : Fin (k + 2) → K, l ⬝ᵥ x = 0 → l ⬝ᵥ x' = 0 →
      (fun j : Fin (k + 1) => B.repr x j.succ) = (fun j : Fin (k + 1) => B.repr x' j.succ) → x = x' := by
    intro x x' hx hx' h
    apply B.repr.injective
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hcoord, hcoord, hx, hx']
    · exact congrFun h j
  have hdlt_mem : ∀ x, l ⬝ᵥ x = 0 → l ⬝ᵥ dlt A u l x = 0 := by
    intro x hx
    rw [dlt, dotProduct_sub, dotProduct_smul, dotProduct_add, hlu, hla]
    simp
  have hD'1 : ∀ x, l ⬝ᵥ x = 0 →
      ((D' - 1) *ᵥ (fun j : Fin (k + 1) => B.repr x j.succ) = 0 ↔ dlt A u l x = 0) := by
    intro x hx
    rw [hD'key x hx]
    constructor
    · intro h
      apply B.repr.injective
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hcoord, hdlt_mem x hx]; simp
      · have := congrFun h j
        simpa using this
    · intro h; rw [h]; funext i; simp
  have hD'2 : ∀ x x', l ⬝ᵥ x = 0 → l ⬝ᵥ x' = 0 →
      (D' - 1) *ᵥ (fun j : Fin (k + 1) => B.repr x j.succ) =
        (D' - 1) *ᵥ (fun j : Fin (k + 1) => B.repr x' j.succ) → dlt A u l x = dlt A u l x' := by
    intro x x' hx hx' h
    rw [hD'key x hx, hD'key x' hx'] at h
    exact hcoordinj _ _ (hdlt_mem x hx) (hdlt_mem x' hx') h
  have hK2 : ∀ x : K, x = 0 ∨ x = 1 := by
    intro x
    by_contra h
    push Not at h
    have h1 : Fintype.card K ≥ 3 := by
      classical
      have : ({0, 1, x} : Finset K).card = 3 := by
        rw [Finset.card_eq_three]
        exact ⟨0, 1, x, zero_ne_one, Ne.symm h.1, Ne.symm h.2, rfl⟩
      calc 3 = ({0, 1, x} : Finset K).card := this.symm
        _ ≤ Fintype.card K := Finset.card_le_univ _
    omega
  have hnr : ¬ RankOne D' := by
    rintro ⟨a', b', ha', hb', hab⟩
    rcases hV3 with ⟨x1, x2, hx1, hx2, d1, d2, d12⟩ | ⟨hk2, hall⟩
    · -- two distinct nonzero images of a rank-one map over F2
      have e1 : (D' - 1) *ᵥ (fun j : Fin (k + 1) => B.repr x1 j.succ) ≠ 0 :=
        fun h => d1 ((hD'1 x1 hx1).1 h)
      have e2 : (D' - 1) *ᵥ (fun j : Fin (k + 1) => B.repr x2 j.succ) ≠ 0 :=
        fun h => d2 ((hD'1 x2 hx2).1 h)
      have e12 : (D' - 1) *ᵥ (fun j : Fin (k + 1) => B.repr x1 j.succ) ≠
          (D' - 1) *ᵥ (fun j : Fin (k + 1) => B.repr x2 j.succ) :=
        fun h => d12 (hD'2 x1 x2 hx1 hx2 h)
      rw [hab] at e1 e2 e12
      simp only [vecMulVec_mulVec] at e1 e2 e12
      rcases hK2 (b' ⬝ᵥ (fun j : Fin (k + 1) => B.repr x1 j.succ)) with h1 | h1 <;>
        rcases hK2 (b' ⬝ᵥ (fun j : Fin (k + 1) => B.repr x2 j.succ)) with h2' | h2' <;>
        simp [h1, h2'] at e1 e2 e12
    · have h0 : D' - 1 = 0 := by
        ext i j
        have hxj : l ⬝ᵥ B j.succ = 0 := hBl j
        have := (hD'1 (B j.succ) hxj).2 (hall _ hxj)
        have hy : (fun j' : Fin (k + 1) => B.repr (B j.succ) j'.succ) = Pi.single j 1 := by
          funext j'
          simp [Finsupp.single_apply, Pi.single_apply, Fin.succ_inj, eq_comm]
        rw [hy] at this
        have := congrFun this i
        simpa [Matrix.mulVec_single_one] using this
      rw [h0] at hab
      obtain ⟨i, hi⟩ : ∃ i, a' i ≠ 0 := by
        by_contra h; push Not at h; exact ha' (funext h)
      obtain ⟨j, hj⟩ : ∃ j, b' j ≠ 0 := by
        by_contra h; push Not at h; exact hb' (funext h)
      have := congrFun (congrFun hab i) j
      simp [vecMulVec_apply] at this
      rcases this with h | h
      · exact hi h
      · exact hj h
  refine ⟨Tm, Ti, r, c, D', h2, h1, by rw [hMat] at hMatD; exact hMatD, ?_, ?_, hcne, hrne, ?_⟩
  · rw [hTm, toMatrix_mulVec_eq B c0]; simp [hcoord, hlc]
  · have : (r0 ᵥ* Ti) 0 = r0 ⬝ᵥ u := by
      simp [vecMul, dotProduct, hTi, Basis.toMatrix_apply, Pi.basisFun_repr, hB0, he]
    rw [this, hru]
  · refine ⟨by rw [hdetD]; exact hdet, hnr, fun h3 => ?_⟩
    intro h1'
    rcases hV3 with ⟨x1, x2, hx1, hx2, d1, d2, d12⟩ | ⟨hk2, hall⟩
    · have e1 : (D' - 1) *ᵥ (fun j : Fin (k + 1) => B.repr x1 j.succ) ≠ 0 :=
        fun h => d1 ((hD'1 x1 hx1).1 h)
      apply e1
      rw [h1']; simp
    · omega

end CFSG.LeanEval.Ore.F2
