module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitVec
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZDefs

/-!
`F₃` analogue of `F2.split_of_vec`: from an admissible pair `(u, l)` build the Schur-complement
splitting with `GoodZ D'`.  `D' - 1 = Q (A - 1)|_H`, `D' + 1 = Q (A + 1)|_H`
(`Q = 1 - (Au) ⊗ l`, `H = ker l`); the rank conditions are given by two independent images (or the
whole map vanishing when `k = 2`).
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K]

/-- the map controlling `D' + 1` -/
@[expose] def dltP {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (u l x : Fin n → K) : Fin n → K :=
  dlt A u l x + (2 : K) • x

theorem rank_ge_two_of_pair {m : ℕ} (E : Matrix (Fin m) (Fin m) K) (a b : Fin m → K)
    (h : ∀ s t : K, s • (E *ᵥ a) + t • (E *ᵥ b) = 0 → s = 0 ∧ t = 0) : 2 ≤ E.rank := by
  have hli : LinearIndependent K ![E *ᵥ a, E *ᵥ b] := by
    rw [LinearIndependent.pair_iff]; exact h
  have h1 := finrank_span_eq_card hli
  simp only [Fintype.card_fin] at h1
  have h2 : Submodule.span K (Set.range ![E *ᵥ a, E *ᵥ b]) ≤ LinearMap.range E.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
  have := Submodule.finrank_mono h2
  rw [Matrix.rank]
  omega

theorem split_of_vec3 (k : ℕ)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hdet : A.det = 1)
    (c0 r0 u l : Fin (k + 2) → K)
    (hlu : l ⬝ᵥ u = 1) (hru : r0 ⬝ᵥ u = 1) (hlc : l ⬝ᵥ c0 = 1)
    (ha : (A - 1) *ᵥ u ≠ 0) (hla : l ⬝ᵥ ((A - 1) *ᵥ u) = 0)
    (hV2 : ∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0)
    (hM : (∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
        ∀ s t : K, s • dlt A u l x1 + t • dlt A u l x2 = 0 → s = 0 ∧ t = 0) ∨
      (k = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dlt A u l x = 0))
    (hP : (∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
        ∀ s t : K, s • dltP A u l x1 + t • dltP A u l x2 = 0 → s = 0 ∧ t = 0) ∨
      (k = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dltP A u l x = 0)) :
    ∃ (T Ti : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (r c : Fin (k + 1) → K)
      (D' : Matrix (Fin (k + 1)) (Fin (k + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ GoodZ D' := by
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
  have hcoordv : ∀ (v w : Fin (k + 2) → K) (s t : K),
      (fun i : Fin (k + 1) => B.repr (s • v + t • w) i.succ) =
        s • (fun i : Fin (k + 1) => B.repr v i.succ) + t • (fun i : Fin (k + 1) => B.repr w i.succ) := by
    intro v w s t; funext i; simp
  have hpair : ∀ (E : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (g : (Fin (k + 2) → K) → (Fin (k + 2) → K)),
      (∀ x, l ⬝ᵥ x = 0 → E *ᵥ (fun j : Fin (k + 1) => B.repr x j.succ) =
        fun i : Fin (k + 1) => B.repr (g x) i.succ) →
      (∀ x, l ⬝ᵥ x = 0 → l ⬝ᵥ g x = 0) → ∀ x1 x2, l ⬝ᵥ x1 = 0 → l ⬝ᵥ x2 = 0 →
      (∀ s t : K, s • g x1 + t • g x2 = 0 → s = 0 ∧ t = 0) → 2 ≤ E.rank := by
    intro E g hE hg x1 x2 hx1 hx2 hind
    refine rank_ge_two_of_pair E (fun j => B.repr x1 j.succ) (fun j => B.repr x2 j.succ) ?_
    intro s t hst
    apply hind s t
    rw [hE x1 hx1, hE x2 hx2, ← hcoordv] at hst
    have hl0 : l ⬝ᵥ (s • g x1 + t • g x2) = 0 := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hg x1 hx1, hg x2 hx2]; simp
    apply hcoordinj _ 0 hl0 (dotProduct_zero _)
    rw [hst]; funext i; simp
  have hzero : ∀ (E : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (g : (Fin (k + 2) → K) → (Fin (k + 2) → K)),
      (∀ x, l ⬝ᵥ x = 0 → E *ᵥ (fun j : Fin (k + 1) => B.repr x j.succ) =
        fun i : Fin (k + 1) => B.repr (g x) i.succ) →
      (∀ x, l ⬝ᵥ x = 0 → g x = 0) → E = 0 := by
    intro E g hE hg0
    ext i j
    have hxj : l ⬝ᵥ B j.succ = 0 := hBl j
    have := hE (B j.succ) hxj
    rw [hg0 _ hxj] at this
    have hy : (fun j' : Fin (k + 1) => B.repr (B j.succ) j'.succ) = Pi.single j 1 := by
      funext j'
      simp [Finsupp.single_apply, Pi.single_apply, Fin.succ_inj, eq_comm]
    rw [hy] at this
    have := congrFun this i
    simpa [Matrix.mulVec_single_one] using this
  have hEM : ∀ x, l ⬝ᵥ x = 0 → (D' - 1) *ᵥ (fun j : Fin (k + 1) => B.repr x j.succ) =
      fun i : Fin (k + 1) => B.repr (dlt A u l x) i.succ := hD'key
  have hEP : ∀ x, l ⬝ᵥ x = 0 → (D' + 1) *ᵥ (fun j : Fin (k + 1) => B.repr x j.succ) =
      fun i : Fin (k + 1) => B.repr (dltP A u l x) i.succ := by
    intro x hx
    have h1 := hD'key x hx
    have e : D' + 1 = (D' - 1) + (2 : K) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> ring
    rw [e, Matrix.add_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i; simp [dltP]
  have hdltP_mem : ∀ x, l ⬝ᵥ x = 0 → l ⬝ᵥ dltP A u l x = 0 := by
    intro x hx
    rw [dltP, dotProduct_add, dotProduct_smul, hdlt_mem x hx, hx]; simp
  have hrM : (D' - 1).rank ≠ 1 ∧ (k = 2 ∨ 2 ≤ (D' - 1).rank) := by
    rcases hM with ⟨x1, x2, hx1, hx2, hi⟩ | ⟨hk2, hall⟩
    · have := hpair _ _ hEM hdlt_mem x1 x2 hx1 hx2 hi
      exact ⟨by omega, Or.inr this⟩
    · have h0 := hzero _ _ hEM hall
      rw [h0]; exact ⟨by simp, Or.inl hk2⟩
  have hrP : (D' + 1).rank ≠ 1 ∧ (k = 2 ∨ 2 ≤ (D' + 1).rank) := by
    rcases hP with ⟨x1, x2, hx1, hx2, hi⟩ | ⟨hk2, hall⟩
    · have := hpair _ _ hEP hdltP_mem x1 x2 hx1 hx2 hi
      exact ⟨by omega, Or.inr this⟩
    · have h0 := hzero _ _ hEP hall
      rw [h0]; exact ⟨by simp, Or.inl hk2⟩
  refine ⟨Tm, Ti, r, c, D', h2, h1, by rw [hMat] at hMatD; exact hMatD, ?_, ?_, hcne, hrne, ?_⟩
  · rw [hTm, toMatrix_mulVec_eq B c0]; simp [hcoord, hlc]
  · have : (r0 ᵥ* Ti) 0 = r0 ⬝ᵥ u := by
      simp [vecMul, dotProduct, hTi, Basis.toMatrix_apply, Pi.basisFun_repr, hB0, he]
    rw [this, hru]
  · refine ⟨by rw [hdetD]; exact hdet, hrM.1, hrP.1, fun h3 h1' => ?_, fun h3 h1' => ?_⟩
    · rcases hrM.2 with hk | h2'
      · omega
      · rw [h1', sub_self, Matrix.rank_zero] at h2'; omega
    · rcases hrP.2 with hk | h2'
      · omega
      · rw [h1', neg_add_cancel, Matrix.rank_zero] at h2'; omega

end CFSG.LeanEval.Ore.F3
