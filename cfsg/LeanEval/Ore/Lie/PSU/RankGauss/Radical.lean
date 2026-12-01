module

public import LeanEval.Ore.Lie.PSU.RankGauss.IxGroup

/-!
# SU_n rank induction: the unipotent radical

Part of the Gauss-decomposition proof that every element of `SU_n(q)` is a commutator up to scalars (see `PSU.RankGaussCore`).  Main declarations: `xB`, `cvec`, `quad_eq_pair`, `pair_add_right`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {k : ℕ}

/-- `c(a) = - J_k σ(a)` -/
@[expose] def cvec (σ : K →+* K) {k : ℕ} (a : Fin k → K) : Fin k → K :=
  fun i => -((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ (fun j => σ (a j))) i

/-- `⟪a⟫ = a · J_k σ(a)` -/
@[expose] def quad (σ : K →+* K) {k : ℕ} (a : Fin k → K) : K :=
  a ⬝ᵥ ((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ (fun j => σ (a j)))

/-- parameters of the unipotent radical -/
@[expose] def Valid (σ : K →+* K) {k : ℕ} (a : Fin k → K) (b : K) : Prop :=
  b + σ b + quad σ a = 0

/-- the matrix `x(a,b)` -/
@[expose] def xB (σ : K →+* K) {k : ℕ} (a : Fin k → K) (b : K) : Matrix (Ix k) (Ix k) K :=
  blk3 1 a b 0 1 (cvec σ a) 0 0 1

/-- the bilinear pairing `a · J_k σ(a')` -/
@[expose] def pair (σ : K →+* K) {k : ℕ} (a a' : Fin k → K) : K :=
  a ⬝ᵥ ((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ (fun j => σ (a' j)))

theorem quad_eq_pair (a : Fin k → K) : quad σ a = pair σ a a := rfl

theorem cvec_add (a a' : Fin k → K) : cvec σ (a + a') = cvec σ a + cvec σ a' := by
  ext i; simp [cvec, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]; ring

theorem cvec_neg (a : Fin k → K) : cvec σ (-a) = - cvec σ a := by
  ext i; simp [cvec, Matrix.mulVec, dotProduct]

theorem pair_add_right (a a' a'' : Fin k → K) : pair σ a (a' + a'') = pair σ a a' + pair σ a a'' := by
  simp [pair, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem xB_mul (a a' : Fin k → K) (b b' : K) :
    xB σ a b * xB σ a' b' = xB σ (a + a') (b + b' - pair σ a a') := by
  unfold xB
  rw [blk3_mul]
  ext i j
  rcases i with ⟨⟩ | ⟨a⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨b⟩ | ⟨⟩ <;>
    simp [blk3, cvec, pair, Matrix.mulVec, dotProduct, Matrix.vecMul, Matrix.one_apply, sub_eq_add_neg,
      mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib] <;> first | done | ring

theorem Jn_mulVec_mulVec (v : Fin k → K) :
    (Jn k : Matrix (Fin k) (Fin k) K) *ᵥ ((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Jn_mul_self, Matrix.one_mulVec]

theorem Jn_vecMul (v : Fin k → K) :
    v ᵥ* (Jn k : Matrix (Fin k) (Fin k) K) = (Jn k : Matrix (Fin k) (Fin k) K) *ᵥ v := by
  rw [← Matrix.mulVec_transpose, Jn_transpose]

theorem map_Jn_mulVec (σ : K →+* K) (v : Fin k → K) :
    (fun i => σ (((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ v) i)) =
      (Jn k : Matrix (Fin k) (Fin k) K) *ᵥ (fun i => σ (v i)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have := congrFun (congrFun (Jn_map (σ := σ) (k := k)) i) j
  simpa using this

theorem E1 (a : Fin k → K) :
    (fun i => σ (a i)) + (Jn k : Matrix (Fin k) (Fin k) K) *ᵥ cvec σ a = 0 := by
  have : cvec σ a = -((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ (fun j => σ (a j))) := rfl
  rw [this, Matrix.mulVec_neg, Jn_mulVec_mulVec]; simp

theorem map_cvec (hσσ : ∀ x, σ (σ x) = x) (a : Fin k → K) :
    (fun i => σ (cvec σ a i)) = -((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ a) := by
  have h1 : (fun i => σ (cvec σ a i)) =
      fun i => -(σ (((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ (fun j => σ (a j))) i)) := by
    ext i; simp [cvec]
  rw [h1]
  have h2 := map_Jn_mulVec σ (fun j => σ (a j))
  simp only [hσσ] at h2
  ext i
  simp only [Pi.neg_apply]
  rw [show σ (((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ fun j => σ (a j)) i) =
    ((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ a) i from congrFun h2 i]

theorem E2 (hσσ : ∀ x, σ (σ x) = x) (a : Fin k → K) :
    (fun i => σ (cvec σ a i)) ᵥ* (Jn k : Matrix (Fin k) (Fin k) K) + a = 0 := by
  rw [map_cvec hσσ, Jn_vecMul, Matrix.mulVec_neg, Jn_mulVec_mulVec]; simp

theorem E3 (hσσ : ∀ x, σ (σ x) = x) (a : Fin k → K) :
    (fun i => σ (cvec σ a i)) ⬝ᵥ ((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ cvec σ a) = quad σ a := by
  rw [map_cvec hσσ]
  have : cvec σ a = -((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ (fun j => σ (a j))) := rfl
  rw [this, Matrix.mulVec_neg, Jn_mulVec_mulVec, quad]
  simp only [neg_dotProduct, dotProduct_neg, neg_neg]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Jn_vecMul]
  simp [dotProduct_comm]

theorem JI_eq : (JI k : Matrix (Ix k) (Ix k) K) = blk3 0 0 1 0 (Jn k) 0 1 0 0 := rfl

theorem blk3_congr {a11 a11' : K} {a12 a12' : Fin k → K} {a13 a13' : K} {a21 a21' : Fin k → K}
    {a22 a22' : Matrix (Fin k) (Fin k) K} {a23 a23' : Fin k → K} {a31 a31' : K}
    {a32 a32' : Fin k → K} {a33 a33' : K} (h11 : a11 = a11') (h12 : a12 = a12') (h13 : a13 = a13')
    (h21 : a21 = a21') (h22 : a22 = a22') (h23 : a23 = a23') (h31 : a31 = a31') (h32 : a32 = a32')
    (h33 : a33 = a33') :
    blk3 a11 a12 a13 a21 a22 a23 a31 a32 a33 = blk3 a11' a12' a13' a21' a22' a23' a31' a32' a33' := by
  subst h11 h12 h13 h21 h22 h23 h31 h32 h33; rfl

theorem xB_unitary (hσσ : ∀ x, σ (σ x) = x) {a : Fin k → K} {b : K} (hv : Valid σ a b) :
    adjI σ (xB σ a b) * JI k * xB σ a b = JI k := by
  have hv' : b + σ b + quad σ a = 0 := hv
  have e1 := E1 (σ := σ) a
  have e2 := E2 hσσ a
  have e3 := E3 hσσ a
  unfold xB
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
  · funext i
    have := congrFun e1 i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    show ((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ cvec σ a) i + σ (a i) = 0
    linear_combination this
  · funext j
    have := congrFun e2 j
    simp only [Pi.add_apply, Pi.zero_apply] at this
    show a j + (((fun j => σ (cvec σ a j)) ᵥ* (Jn k : Matrix (Fin k) (Fin k) K)) j) = 0
    linear_combination this
  · have h3 : ((fun j => σ (cvec σ a j)) ᵥ* (Jn k : Matrix (Fin k) (Fin k) K)) ⬝ᵥ cvec σ a = quad σ a := by
      rw [← Matrix.dotProduct_mulVec]; exact e3
    show b + ((fun j => σ (cvec σ a j)) ᵥ* (Jn k : Matrix (Fin k) (Fin k) K)) ⬝ᵥ cvec σ a + σ b = 0
    rw [h3]; linear_combination hv'

theorem det_blk3_upper (a11 : K) (a12 : Fin k → K) (a13 : K) (a22 : Matrix (Fin k) (Fin k) K)
    (a23 : Fin k → K) (a33 : K) :
    (blk3 a11 a12 a13 0 a22 a23 0 0 a33).det = a11 * a22.det * a33 := by
  have : blk3 a11 a12 a13 0 a22 a23 0 0 a33 =
      Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a11)
        (Matrix.of fun (_ : Unit) (j : Fin k ⊕ Unit) => Sum.elim a12 (fun _ => a13) j) 0
        (Matrix.fromBlocks a22 (Matrix.of fun i (_ : Unit) => a23 i) 0 (Matrix.of fun _ _ => a33)) := by
    ext i j
    rcases i with ⟨⟩ | ⟨i⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨j⟩ | ⟨⟩ <;> simp [blk3]
  rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
  simp [mul_assoc]

theorem det_xB (a : Fin k → K) (b : K) : (xB σ a b).det = 1 := by
  unfold xB
  rw [det_blk3_upper]; simp

/-- generic unitarity computation for an upper block-unitriangular matrix -/
theorem unitary_comp (a : Fin k → K) (b : K) (c : Fin k → K) :
    adjI σ (blk3 1 a b 0 1 c 0 0 1) * JI k * blk3 1 a b 0 1 c 0 0 1 =
      blk3 0 0 1 0 (Jn k) ((fun i => σ (a i)) + (Jn k : Matrix (Fin k) (Fin k) K) *ᵥ c) 1
        ((fun i => σ (c i)) ᵥ* (Jn k : Matrix (Fin k) (Fin k) K) + a)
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

theorem cvec_of_eq (hσσ : ∀ x, σ (σ x) = x) {a c : Fin k → K}
    (h : (fun i => σ (a i)) + (Jn k : Matrix (Fin k) (Fin k) K) *ᵥ c = 0) : c = cvec σ a := by
  have h2 := congrArg (fun v => (Jn k : Matrix (Fin k) (Fin k) K) *ᵥ v) h
  simp only [Matrix.mulVec_add, Jn_mulVec_mulVec, Matrix.mulVec_zero] at h2
  funext i
  have := congrFun h2 i
  simp only [Pi.add_apply, Pi.zero_apply] at this
  simp only [cvec]
  linear_combination this

/-- an upper block-unitriangular unitary matrix is some `x(a,b)` -/
theorem shape_R (hσσ : ∀ x, σ (σ x) = x) {a c : Fin k → K} {b : K}
    (hU : adjI σ (blk3 1 a b 0 1 c 0 0 1) * JI k * blk3 1 a b 0 1 c 0 0 1 = JI k) :
    c = cvec σ a ∧ Valid σ a b := by
  rw [unitary_comp, JI_eq] at hU
  obtain ⟨-, -, -, -, -, h23, -, h32, h33⟩ := blk3_inj hU
  have hc : c = cvec σ a := cvec_of_eq hσσ (by simpa using h23)
  refine ⟨hc, ?_⟩
  have e3 := E3 hσσ a
  subst hc
  have : (fun i => σ (cvec σ a i)) ᵥ* (Jn k : Matrix (Fin k) (Fin k) K) ⬝ᵥ cvec σ a = quad σ a := by
    rw [← Matrix.dotProduct_mulVec]; exact e3
  rw [this] at h33
  exact h33

theorem map_pair (hσσ : ∀ x, σ (σ x) = x) (a a' : Fin k → K) : σ (pair σ a a') = pair σ a' a := by
  have h1 : σ (pair σ a a') = (fun i => σ (a i)) ⬝ᵥ ((Jn k : Matrix (Fin k) (Fin k) K) *ᵥ a') := by
    unfold pair
    have h := map_Jn_mulVec σ (fun j => σ (a' j))
    simp only [hσσ] at h
    simp only [dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact congrFun h i
  rw [h1]
  unfold pair
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Jn_vecMul]

theorem quad_add (hσσ : ∀ x, σ (σ x) = x) (a a' : Fin k → K) :
    quad σ (a + a') = quad σ a + quad σ a' + pair σ a a' + pair σ a' a := by
  simp only [quad_eq_pair, pair, Pi.add_apply, map_add]
  have : (fun j => σ (a j) + σ (a' j)) = (fun j => σ (a j)) + (fun j => σ (a' j)) := rfl
  rw [this]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  ring

theorem valid_mul (hσσ : ∀ x, σ (σ x) = x) {a a' : Fin k → K} {b b' : K} (h : Valid σ a b)
    (h' : Valid σ a' b') : Valid σ (a + a') (b + b' - pair σ a a') := by
  have h1 : b + σ b + quad σ a = 0 := h
  have h2 : b' + σ b' + quad σ a' = 0 := h'
  show _ + σ _ + _ = 0
  rw [quad_add hσσ, map_sub, map_add, map_pair hσσ]
  linear_combination h1 + h2

theorem map_neg_fun (a : Fin k → K) : (fun j => σ ((-a) j)) = -(fun j => σ (a j)) := by
  ext j; simp

theorem pair_neg (a a' : Fin k → K) : pair σ a (-a') = - pair σ a a' := by
  unfold pair
  rw [map_neg_fun, Matrix.mulVec_neg, dotProduct_neg]

theorem quad_neg (a : Fin k → K) : quad σ (-a) = quad σ a := by
  rw [quad_eq_pair, quad_eq_pair, pair, pair, map_neg_fun, Matrix.mulVec_neg, dotProduct_neg,
    neg_dotProduct, neg_neg]

theorem xB_zero : xB σ (0 : Fin k → K) 0 = 1 := by
  unfold xB
  rw [blk3_one]
  congr 1
  ext i
  have : (fun j => σ ((0 : Fin k → K) j)) = 0 := by ext j; simp
  simp only [cvec, this, Matrix.mulVec_zero, Pi.neg_apply, Pi.zero_apply, neg_zero]
  have h0 : (fun _ : Fin k => σ (0 : K)) = 0 := by ext; simp
  simp [h0, Matrix.mulVec, dotProduct]

@[expose] noncomputable def mkI (M : Matrix (Ix k) (Ix k) K) (h : M.det = 1) : GL (Ix k) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [h]; exact one_ne_zero)

theorem coe_mkI (M : Matrix (Ix k) (Ix k) K) (h : M.det = 1) :
    ((mkI M h : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) = M := rfl

@[expose] noncomputable def xG (σ : K →+* K) (a : Fin k → K) (b : K) : GL (Ix k) K :=
  mkI (xB σ a b) (det_xB a b)

theorem xG_mul (a a' : Fin k → K) (b b' : K) :
    xG σ a b * xG σ a' b' = xG σ (a + a') (b + b' - pair σ a a') := by
  apply Units.ext
  exact xB_mul a a' b b'

theorem xG_zero : xG σ (0 : Fin k → K) 0 = 1 := by
  apply Units.ext
  exact xB_zero

theorem xG_mul_inv (hσσ : ∀ x, σ (σ x) = x) {a : Fin k → K} {b : K} (h : Valid σ a b) :
    xG σ a b * xG σ (-a) (σ b) = 1 := by
  rw [xG_mul, ← xG_zero (σ := σ) (k := k)]
  congr 1
  · simp
  · rw [pair_neg]
    have h1 : b + σ b + quad σ a = 0 := h
    rw [quad_eq_pair] at h1
    linear_combination h1

/-- the unipotent radical of the stabiliser of the isotropic line `⟨e₀⟩` -/
@[expose] def RI (σ : K →+* K) (hσσ : ∀ x, σ (σ x) = x) (k : ℕ) : Subgroup (GL (Ix k) K) where
  carrier := {X | ∃ (a : Fin k → K) (b : K), Valid σ a b ∧ X = xG σ a b}
  one_mem' := ⟨0, 0, by simp [Valid, quad, pair], xG_zero.symm⟩
  mul_mem' := by
    rintro X Y ⟨a, b, hab, rfl⟩ ⟨a', b', hab', rfl⟩
    exact ⟨a + a', b + b' - pair σ a a', valid_mul hσσ hab hab', xG_mul a a' b b'⟩
  inv_mem' := by
    rintro X ⟨a, b, hab, rfl⟩
    refine ⟨-a, σ b, ?_, inv_eq_of_mul_eq_one_right (xG_mul_inv hσσ hab)⟩
    have h1 : b + σ b + quad σ a = 0 := hab
    show σ b + σ (σ b) + quad σ (-a) = 0
    rw [quad_neg, hσσ]; linear_combination h1

theorem xG_mem_RI (hσσ : ∀ x, σ (σ x) = x) {a : Fin k → K} {b : K} (h : Valid σ a b) :
    xG σ a b ∈ RI σ hσσ k := ⟨a, b, h, rfl⟩

theorem xG_mem_SUI (hσσ : ∀ x, σ (σ x) = x) {a : Fin k → K} {b : K} (h : Valid σ a b) :
    xG σ a b ∈ SUI σ k := ⟨xB_unitary hσσ h, det_xB a b⟩

theorem RI_le_SUI (hσσ : ∀ x, σ (σ x) = x) : RI σ hσσ k ≤ SUI σ k := by
  rintro X ⟨a, b, hab, rfl⟩
  exact xG_mem_SUI hσσ hab

end CFSG.LeanEval.Ore.SUn
