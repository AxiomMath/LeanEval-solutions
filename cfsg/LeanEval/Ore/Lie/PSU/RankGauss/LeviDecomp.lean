module

public import LeanEval.Ore.Lie.PSU.RankGauss.LeviConcrete

/-!
# SU_n rank induction: decomposition via last row

Part of the Gauss-decomposition proof that every element of `SU_n(q)` is a commutator up to scalars (see `PSU.RankGaussCore`).  Main declarations: `last_row_valid`, `row_shape`, `mkF`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {k : ℕ}

theorem JI_mul_self' : (JI k : Matrix (Ix k) (Ix k) K) * JI k = 1 := JI_mul_self

/-- rows of a unitary matrix are orthonormal too -/
theorem row_id_I {g : GL (Ix k) K} (hg : g ∈ UI σ k) :
    (g : Matrix (Ix k) (Ix k) K) * JI k * adjI σ (g : Matrix (Ix k) (Ix k) K) = JI k := by
  have h := hg
  change adjI σ (g : Matrix (Ix k) (Ix k) K) * JI k * (g : Matrix (Ix k) (Ix k) K) = JI k at h
  have h1 : (JI k * adjI σ (g : Matrix (Ix k) (Ix k) K) * JI k) * (g : Matrix (Ix k) (Ix k) K) = 1 := by
    calc _ = JI k * (adjI σ (g : Matrix (Ix k) (Ix k) K) * JI k * (g : Matrix (Ix k) (Ix k) K)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, JI_mul_self]
  have h2 := (Matrix.mul_eq_one_comm_of_card_eq (Ix k) (Ix k) K rfl).mp h1
  calc (g : Matrix (Ix k) (Ix k) K) * JI k * adjI σ (g : Matrix (Ix k) (Ix k) K)
      = (g : Matrix (Ix k) (Ix k) K) * JI k * adjI σ (g : Matrix (Ix k) (Ix k) K) * (JI k * JI k) := by
        rw [JI_mul_self, Matrix.mul_one]
    _ = ((g : Matrix (Ix k) (Ix k) K) * (JI k * adjI σ (g : Matrix (Ix k) (Ix k) K) * JI k)) * JI k := by
        simp only [Matrix.mul_assoc]
    _ = JI k := by rw [h2, Matrix.one_mul]

theorem quad_vecMul_Jn (v : Fin k → K) :
    quad σ (v ᵥ* (Jn k : Matrix (Fin k) (Fin k) K)) = (v ᵥ* (Jn k : Matrix (Fin k) (Fin k) K)) ⬝ᵥ
      (fun j => σ (v j)) := by
  unfold quad
  have h1 : (fun j => σ ((v ᵥ* (Jn k : Matrix (Fin k) (Fin k) K)) j)) =
      (Jn k : Matrix (Fin k) (Fin k) K) *ᵥ (fun j => σ (v j)) := by
    rw [Jn_vecMul]; exact map_Jn_mulVec σ v
  rw [h1, Jn_mulVec_mulVec]

theorem last_row_valid (hσσ : ∀ x, σ (σ x) = x) {g : GL (Ix k) K} (hg : g ∈ UI σ k)
    (h33 : (g : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) (.inr (.inr ())) = 1) :
    Valid σ ((fun j => (g : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) (.inr (.inl j))) ᵥ*
        (Jn k : Matrix (Fin k) (Fin k) K)) ((g : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) (.inl ())) := by
  have h := congrFun (congrFun (row_id_I hg) (.inr (.inr ()))) (.inr (.inr ()))
  simp [JI, blk3, Matrix.mul_apply, Fintype.sum_sum_type, adjI, h33] at h
  show _ + σ _ + _ = 0
  rw [quad_vecMul_Jn]
  simp only [Matrix.vecMul, dotProduct]
  linear_combination h

/-- generic unitarity computation for an upper block-unitriangular matrix with Levi part `M` -/
theorem unitary_comp_M (u : Fin k → K) (b : K) (c : Fin k → K) (M : Matrix (Fin k) (Fin k) K) :
    adjI σ (blk3 1 u b 0 M c 0 0 1) * JI k * blk3 1 u b 0 M c 0 0 1 =
      blk3 0 0 1 0 (adjN σ M * Jn k * M)
        ((fun i => σ (u i)) + (adjN σ M * Jn k) *ᵥ c) 1
        ((fun i => σ (c i)) ᵥ* (Jn k : Matrix (Fin k) (Fin k) K) ᵥ* M + u)
        (b + σ b + (fun i => σ (c i)) ᵥ* (Jn k : Matrix (Fin k) (Fin k) K) ⬝ᵥ c) := by
  rw [adjI_blk3, JI_eq, blk3_mul, blk3_mul]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [adjN_one, Matrix.vecMul_zero, Matrix.zero_vecMul, dotProduct_zero, zero_dotProduct,
    Matrix.mulVec_zero, Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.vecMul_one, Matrix.mul_one,
    Matrix.one_mul]
  all_goals try rfl
  · funext j; simp [Matrix.vecMul, dotProduct]
  · have : (fun j => ((fun j : Fin k => (0 : K)) ᵥ* (Jn k : Matrix (Fin k) (Fin k) K)) j) = 0 := by
      funext j; simp [Matrix.vecMul, dotProduct]
    rw [this, zero_dotProduct]
  · funext i; simp only [Pi.add_apply]; exact add_comm _ _
  · funext j; simp only [Pi.add_apply]; exact add_comm _ _
  · ring

theorem c_eq {M : Matrix (Fin k) (Fin k) K} (hM : adjN σ M * Jn k * M = Jn k) {u c : Fin k → K}
    (h : (fun i => σ (u i)) + (adjN σ M * Jn k) *ᵥ c = 0) : c = M *ᵥ cvec σ u := by
  have h1 : (adjN σ M * Jn k) * (M * Jn k) = 1 := by
    calc (adjN σ M * Jn k) * (M * Jn k) = (adjN σ M * Jn k * M) * Jn k := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM, Jn_mul_self]
  have h2 : (M * Jn k) * (adjN σ M * Jn k) = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin k) (Fin k) K rfl).mp h1
  have h3 : (adjN σ M * Jn k) *ᵥ c = -(fun i => σ (u i)) := by
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    simp only [Pi.neg_apply]
    linear_combination this
  calc c = ((M * Jn k) * (adjN σ M * Jn k)) *ᵥ c := by rw [h2, Matrix.one_mulVec]
    _ = (M * Jn k) *ᵥ ((adjN σ M * Jn k) *ᵥ c) := by rw [Matrix.mulVec_mulVec]
    _ = (M * Jn k) *ᵥ (-(fun i => σ (u i))) := by rw [h3]
    _ = M *ᵥ cvec σ u := by
        rw [Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]
        have : cvec σ u = -((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ (fun j => σ (u j))) := rfl
        rw [this, Matrix.mulVec_neg]

theorem row_shape (a11 : K) (a12 : Fin k → K) (a13 : K) (a21 : Fin k → K)
    (a22 : Matrix (Fin k) (Fin k) K) (a23 : Fin k → K)
    (h : blk3 a11 a12 a13 a21 a22 a23 0 0 1 * JI k * adjI σ (blk3 a11 a12 a13 a21 a22 a23 0 0 1) = JI k) :
    a11 = 1 ∧ a21 = 0 ∧ Valid σ a12 a13 := by
  rw [adjI_blk3, JI_eq, blk3_mul, blk3_mul] at h
  obtain ⟨h11, -, h13, -, -, h23, -, -, -⟩ := blk3_inj h
  simp at h11 h13 h23
  have ha11 : a11 = 1 := h13
  subst ha11
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    have := congrFun h23 i
    simpa [Matrix.mulVec, dotProduct] using this
  · show _ + σ _ + _ = 0
    have e : ((a12 ᵥ* (Jn k : Matrix (Fin k) (Fin k) K)) ⬝ᵥ fun i => σ (a12 i)) = quad σ a12 := by
      unfold quad
      rw [Matrix.dotProduct_mulVec]
    rw [← e]
    simp only [map_one] at h11
    linear_combination h11

/-- a `GL` element from a determinant-one matrix -/
@[expose] noncomputable def mkF (M : Matrix (Fin k) (Fin k) K) (h : M.det = 1) : GL (Fin k) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [h]; exact one_ne_zero)

theorem coe_mkF (M : Matrix (Fin k) (Fin k) K) (h : M.det = 1) :
    ((mkF M h : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) = M := rfl

theorem dB_mul_xB (M : Matrix (Fin k) (Fin k) K) (u : Fin k → K) (b : K) :
    dB 1 M 1 * xB σ u b = blk3 1 u b 0 M (M *ᵥ cvec σ u) 0 0 1 := by
  unfold dB xB
  rw [blk3_mul]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [Matrix.vecMul_zero, Matrix.zero_vecMul, dotProduct_zero, zero_dotProduct,
    Matrix.mulVec_zero, Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.vecMul_one, Matrix.mul_one,
    Matrix.one_mul]
  all_goals first | rfl | (funext j; simp [Matrix.vecMul, dotProduct]) | skip

theorem P_decomp (hσσ : ∀ x, σ (σ x) = x) {y : GL (Ix k) K} (hy : y ∈ SUI σ k)
    (hrow : ∀ j, (y : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) j =
      (1 : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) j) :
    ∃ (u : Fin k → K) (b : K) (M : GL (Fin k) K), M ∈ SUn σ k ∧ Valid σ u b ∧
      y = dI 1 M 1 * xG σ u b := by
  set Y := (y : Matrix (Ix k) (Ix k) K) with hYdef
  have e31 : Y (.inr (.inr ())) (.inl ()) = 0 := by simpa using hrow (.inl ())
  have e32 : ∀ j, Y (.inr (.inr ())) (.inr (.inl j)) = 0 := fun j => by simpa using hrow (.inr (.inl j))
  have e33 : Y (.inr (.inr ())) (.inr (.inr ())) = 1 := by simpa using hrow (.inr (.inr ()))
  have hY : Y = blk3 (Y (.inl ()) (.inl ())) (fun b => Y (.inl ()) (.inr (.inl b)))
      (Y (.inl ()) (.inr (.inr ()))) (fun a => Y (.inr (.inl a)) (.inl ()))
      (Matrix.of fun a b => Y (.inr (.inl a)) (.inr (.inl b))) (fun a => Y (.inr (.inl a)) (.inr (.inr ())))
      0 0 1 := by
    conv_lhs => rw [blk3_ext (M := Y)]
    rw [e31, e33]
    congr 1
    funext b; exact e32 b
  generalize Y (.inl ()) (.inl ()) = a11 at hY
  generalize (fun b => Y (.inl ()) (.inr (.inl b))) = u at hY
  generalize Y (.inl ()) (.inr (.inr ())) = b at hY
  generalize (fun a => Y (.inr (.inl a)) (.inl ())) = a21 at hY
  generalize (Matrix.of fun a b => Y (.inr (.inl a)) (.inr (.inl b))) = M at hY
  generalize (fun a => Y (.inr (.inl a)) (.inr (.inr ()))) = c at hY
  have hrowI := row_id_I hy.1
  rw [← hYdef, hY] at hrowI
  obtain ⟨h11, h21, hv⟩ := row_shape _ _ _ _ _ _ hrowI
  subst h11 h21
  have hU := hy.1
  change adjI σ Y * JI k * Y = JI k at hU
  rw [hY, unitary_comp_M, JI_eq] at hU
  obtain ⟨-, -, -, -, hWW, hWl, -, -, -⟩ := blk3_inj hU
  have hdet : M.det = 1 := by
    have := hy.2
    rw [← hYdef, hY, det_blk3_upper] at this
    simpa using this
  have hc := c_eq hWW (by simpa using hWl)
  refine ⟨u, b, mkF M hdet, ⟨?_, hdet⟩, hv, ?_⟩
  · exact hWW
  · apply Units.ext
    rw [Units.val_mul, coe_dI, coe_xG, ← hYdef, hY, hc]
    simp only [coe_mkF, Units.val_one]
    exact (dB_mul_xB M u b).symm

theorem JI_xB_JI (a : Fin k → K) (b : K) :
    JI k * xB σ a b * JI k =
      blk3 1 0 0 (fun i => -σ (a i)) 1 0 b (a ᵥ* (Jn k : Matrix (Fin k) (Fin k) K)) 1 := by
  rw [JI_eq]; unfold xB
  rw [blk3_mul, blk3_mul]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [Matrix.vecMul_zero, Matrix.zero_vecMul, dotProduct_zero, zero_dotProduct,
    Matrix.mulVec_zero, Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.vecMul_one, Matrix.mul_one,
    Matrix.one_mul]
  all_goals try rfl
  · funext j; simp [Matrix.vecMul, dotProduct]
  · funext i
    have := congrFun (E1 (σ := σ) a) i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    show ((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ cvec σ a) i = -σ (a i)
    linear_combination this
  · exact Jn_mul_self

/-- **Levi decomposition** (`S3`): `g ∈ SU` with `g_{nn} = 1` is `emb(M) · x · z`. -/
theorem levi_decomp (hσσ : ∀ x, σ (σ x) = x) {g : GL (Ix k) K} (hg : g ∈ SUI σ k)
    (h33 : (g : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) (.inr (.inr ())) = 1) :
    ∃ M : GL (Fin k) K, M ∈ SUn σ k ∧ ∃ x ∈ RI σ hσσ k, ∃ z ∈ RI' σ hσσ k,
      g = dI 1 M 1 * x * z := by
  set v : Fin k → K := fun j => (g : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) (.inr (.inl j)) with hv
  set a' := v ᵥ* (Jn k : Matrix (Fin k) (Fin k) K) with ha'
  set b' := (g : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) (.inl ()) with hb'
  have hval : Valid σ a' b' := last_row_valid hσσ hg.1 h33
  set z : GL (Ix k) K := Jg k * xG σ a' b' * Jg k with hz
  have hzR : z ∈ RI' σ hσσ k := mem_RI'.2 ⟨xG σ a' b', xG_mem_RI hσσ hval, rfl⟩
  have hzS : z ∈ SUI σ k := RI'_le_SUI hσσ hzR
  have hzrow : ∀ l, (z : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) l =
      (g : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) l := by
    intro l
    have : (z : Matrix (Ix k) (Ix k) K) = JI k * xB σ a' b' * JI k := by
      rw [hz]; simp only [Units.val_mul, coe_Jg]; rfl
    rw [this, JI_xB_JI]
    rcases l with ⟨⟩ | j | ⟨⟩
    · simp [blk3, hb']
    · simp [blk3, ha', Matrix.vecMul_vecMul, Jn_mul_self, hv]
    · simp [blk3, h33]
  set y := g * z⁻¹ with hy
  have hyS : y ∈ SUI σ k := (SUI σ k).mul_mem hg ((SUI σ k).inv_mem hzS)
  have hyrow : ∀ j, (y : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) j =
      (1 : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) j := by
    intro j
    have hzz : (z : Matrix (Ix k) (Ix k) K) * ((z⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) = 1 := by
      rw [← Units.val_mul]; simp
    have h2 := congrFun (congrFun hzz (.inr (.inr ()))) j
    rw [Matrix.mul_apply] at h2
    rw [hy, Units.val_mul, Matrix.mul_apply, ← h2]
    exact Finset.sum_congr rfl fun l _ => by rw [hzrow l]
  obtain ⟨u, b, M, hM, hvu, hyd⟩ := P_decomp hσσ hyS hyrow
  refine ⟨M, hM, xG σ u b, xG_mem_RI hσσ hvu, z, hzR, ?_⟩
  rw [← hyd, hy, inv_mul_cancel_right]

end CFSG.LeanEval.Ore.SUn
