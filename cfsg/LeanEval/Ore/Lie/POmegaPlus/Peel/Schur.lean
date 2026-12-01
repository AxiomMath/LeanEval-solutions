module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.Embed
public import LeanEval.Ore.Lie.POmegaPlus.Peel.DetSchur

/-!
# The Schur complement at the pivot `M(f₀,f₀) = 1`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

theorem splitP_epsP (n : ℕ) (b : Fin n ⊕ Fin n) : splitP n (epsP n b) = .inl b := by
  simp [epsP]

theorem splitP_e0 (n : ℕ) : splitP n (.inl 0) = .inr false := by simp [splitP]
theorem splitP_f0 (n : ℕ) : splitP n (.inr 0) = .inr true := by simp [splitP]

theorem epsP_ne_f0 (n : ℕ) (b : Fin n ⊕ Fin n) : epsP n b ≠ .inr 0 := by
  intro h
  have := congrArg (splitP n) h
  rw [splitP_epsP, splitP_f0] at this
  exact absurd this (by simp)

theorem epsP_ne_e0 (n : ℕ) (b : Fin n ⊕ Fin n) : epsP n b ≠ .inl 0 := by
  intro h
  have := congrArg (splitP n) h
  rw [splitP_epsP, splitP_e0] at this
  exact absurd this (by simp)


/-- A vector of the sub-model, extended by `0` on `e₀, f₀`. -/
@[expose] def extV (n : ℕ) (x : Fin n ⊕ Fin n → K) : Fin (n + 1) ⊕ Fin (n + 1) → K :=
  fun a => Sum.elim x (fun _ => 0) (splitP n a)

theorem extV_eps (n : ℕ) (x : Fin n ⊕ Fin n → K) (b : Fin n ⊕ Fin n) : extV n x (epsP n b) = x b := by
  simp [extV, splitP_epsP]

theorem extV_e0 (n : ℕ) (x : Fin n ⊕ Fin n → K) : extV n x (.inl 0) = 0 := by
  simp [extV, splitP_e0]

theorem extV_f0 (n : ℕ) (x : Fin n ⊕ Fin n → K) : extV n x (.inr 0) = 0 := by
  simp [extV, splitP_f0]

/-- `M x` for `x` supported on the sub-model. -/
theorem mulVec_extV (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (x : Fin n ⊕ Fin n → K) (a : Fin (n + 1) ⊕ Fin (n + 1)) :
    (M *ᵥ extV n x) a = ∑ j, M a (epsP n j) * x j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← (splitP n).symm.sum_comp, Fintype.sum_sum_type]
  simp [extV, epsP, Equiv.apply_symm_apply]

/-- The pivot Schur complement (a matrix of the sub-model). -/
@[expose] def schurP (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fun i j => M (epsP n i) (epsP n j) - M (epsP n i) (.inr 0) * M (.inr 0) (epsP n j)

/-- The vector `w = x - (Mx)(f₀) f₀`: `M w` restricts to `S x` and has `f₀`-coordinate `0`. -/
theorem schur_key (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hp : M (.inr 0) (.inr 0) = 1) (x : Fin n ⊕ Fin n → K) :
    let w : Fin (n + 1) ⊕ Fin (n + 1) → K := extV n x - (M *ᵥ extV n x) (.inr 0) • Pi.single (.inr 0) 1
    (∀ i, (M *ᵥ w) (epsP n i) = (schurP n M *ᵥ x) i) ∧ (M *ᵥ w) (.inr 0) = 0 := by
  intro w
  have hw : M *ᵥ w = M *ᵥ extV n x - (M *ᵥ extV n x) (.inr 0) • (M *ᵥ Pi.single (.inr 0) 1) := by
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul]
  refine ⟨fun i => ?_, ?_⟩
  · rw [hw, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_single_one, smul_eq_mul, mulVec_extV, mulVec_extV]
    simp only [Matrix.col_apply]
    simp only [schurP, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  · rw [hw, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_single_one, smul_eq_mul]
    simp only [Matrix.col_apply, hp]; ring

theorem schur_quad (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hM : ∀ v, StatedQuadPlus (n + 1) K (M *ᵥ v) = StatedQuadPlus (n + 1) K v)
    (hp : M (.inr 0) (.inr 0) = 1) (x : Fin n ⊕ Fin n → K) :
    StatedQuadPlus n K (schurP n M *ᵥ x) = StatedQuadPlus n K x := by
  obtain ⟨h1, h2⟩ := schur_key n M hp x
  set w : Fin (n + 1) ⊕ Fin (n + 1) → K :=
    extV n x - (M *ᵥ extV n x) (.inr 0) • Pi.single (.inr 0) 1 with hw
  have e1 := hM w
  rw [quadP_split, quadP_split] at e1
  have h3 : StatedQuadPlus n K (fun b => (M *ᵥ w) (epsP n b)) = StatedQuadPlus n K (schurP n M *ᵥ x) := by
    congr 1; funext b; exact h1 b
  have h4 : w (.inl 0) = 0 := by simp [hw, extV_e0]
  have h5 : (fun b => w (epsP n b)) = x := by
    funext b; simp [hw, extV_eps, Pi.single_eq_of_ne (epsP_ne_f0 n b)]
  rw [h2, h3, h4, h5] at e1
  simpa using e1

theorem quadPlus_add (n : ℕ) (v w : Fin n ⊕ Fin n → K) :
    StatedQuadPlus n K (v + w) = StatedQuadPlus n K v + StatedQuadPlus n K w +
      ∑ i, (v (.inl i) * w (.inr i) + v (.inr i) * w (.inl i)) := by
  simp only [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, Pi.add_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- A `Q`-preserving linear map of the hyperbolic space is injective. -/
theorem injective_of_quad (n : ℕ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (hS : ∀ x, StatedQuadPlus n K (S *ᵥ x) = StatedQuadPlus n K x) :
    Function.Injective S.mulVec := by
  have key : ∀ x, S *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hQ0 : StatedQuadPlus n K x = 0 := by
      rw [← hS x, hx]; simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore]
    have hpol : ∀ x' : Fin n ⊕ Fin n → K, ∑ i, (x (.inl i) * x' (.inr i) + x (.inr i) * x' (.inl i)) = 0 := by
      intro x'
      have h1 := hS (x + x')
      rw [Matrix.mulVec_add, hx, zero_add, hS x', quadPlus_add, hQ0, zero_add] at h1
      linear_combination -h1
    funext a
    rcases a with i | i
    · have := hpol (Pi.single (.inr i) 1)
      simpa [Pi.single_apply] using this
    · have := hpol (Pi.single (.inl i) 1)
      simpa [Pi.single_apply] using this
  intro x y h
  exact sub_eq_zero.1 (key (x - y) (by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 h))

theorem schur_isUnit (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hM : ∀ v, StatedQuadPlus (n + 1) K (M *ᵥ v) = StatedQuadPlus (n + 1) K v)
    (hp : M (.inr 0) (.inr 0) = 1) : IsUnit (schurP n M) :=
  Matrix.mulVec_injective_iff_isUnit.1 (injective_of_quad n _ (schur_quad n M hM hp))

/-- The Levi part `g'` of an isometry with pivot `1`, as an element of the sub-model's `GL`. -/
theorem schur_exists (n : ℕ) {M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K}
    (hM : M ∈ isoGrp (StatedQuadPlus (n + 1) K))
    (hp : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1) :
    ∃ g' : GL (Fin n ⊕ Fin n) K, g' ∈ isoGrp (StatedQuadPlus n K) ∧
      (g' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
        schurP n (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) := by
  have hM' := (mem_isoGrp_iff _ _).1 hM
  have hu := schur_isUnit n (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) hM' hp
  refine ⟨hu.unit, ?_, hu.unit_spec⟩
  rw [mem_isoGrp_iff]
  intro x
  rw [hu.unit_spec]
  exact schur_quad n _ hM' hp x

/-- The matrix `M` in the block form `(Fin n ⊕ Fin n) ⊕ Bool`. -/
@[expose] def tildeP (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    Matrix ((Fin n ⊕ Fin n) ⊕ Bool) ((Fin n ⊕ Fin n) ⊕ Bool) K :=
  M.submatrix (splitP n).symm (splitP n).symm

theorem schurP_eq (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    schurP n M = (tildeP n M).toBlocks₁₁ -
      Matrix.vecMulVec (fun k => tildeP n M (.inl k) (.inr true)) (fun l => tildeP n M (.inr true) (.inl l)) := by
  ext i j
  simp [schurP, tildeP, Matrix.toBlocks₁₁, Matrix.vecMulVec_apply]
  rfl

theorem tildeP_conj (n : ℕ) (g g' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    tildeP n ((Matrix.fromBlocks g 0 0 (1 : Matrix Bool Bool K)).submatrix (splitP n) (splitP n) * M *
      (Matrix.fromBlocks g' 0 0 (1 : Matrix Bool Bool K)).submatrix (splitP n) (splitP n)) =
    Matrix.fromBlocks g 0 0 1 * tildeP n M * Matrix.fromBlocks g' 0 0 1 := by
  unfold tildeP
  rw [← Matrix.submatrix_mul_equiv _ _ (splitP n).symm (splitP n).symm (splitP n).symm,
    ← Matrix.submatrix_mul_equiv _ _ (splitP n).symm (splitP n).symm (splitP n).symm]
  simp [Matrix.submatrix_submatrix]

theorem schur_conj (n : ℕ) (g : GL (Fin n ⊕ Fin n) K) (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hp : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1) :
    ((embGLP n g * M * (embGLP n g)⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
      Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1 ∧
    schurP n ((embGLP n g * M * (embGLP n g)⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
      Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) =
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
        schurP n (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *
        ((g⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
  have hval : ((embGLP n g * M * (embGLP n g)⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
      Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) =
      (Matrix.fromBlocks (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) 0 0
        (1 : Matrix Bool Bool K)).submatrix (splitP n) (splitP n) *
      (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *
      (Matrix.fromBlocks ((g⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) 0 0
        (1 : Matrix Bool Bool K)).submatrix (splitP n) (splitP n) := by
    rw [Units.val_mul, Units.val_mul, ← map_inv, embGLP_val, embGLP_val]
  have hT := tildeP_conj n (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    ((g⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
  rw [← hval] at hT
  set A := (tildeP n (M : Matrix _ _ K)).toBlocks₁₁
  set B := (tildeP n (M : Matrix _ _ K)).toBlocks₁₂
  set C := (tildeP n (M : Matrix _ _ K)).toBlocks₂₁
  set D := (tildeP n (M : Matrix _ _ K)).toBlocks₂₂
  have hM : tildeP n (M : Matrix _ _ K) = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks _).symm
  have hT' : tildeP n ((embGLP n g * M * (embGLP n g)⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
      Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) =
      Matrix.fromBlocks ((g : Matrix _ _ K) * A * ((g⁻¹ : GL _ K) : Matrix _ _ K)) ((g : Matrix _ _ K) * B)
        (C * ((g⁻¹ : GL _ K) : Matrix _ _ K)) D := by
    rw [hT, hM]
    simp [Matrix.fromBlocks_multiply, Matrix.coe_units_inv]
    exact ⟨rfl, rfl⟩
  have hD : D (true) (true) = 1 := by
    have e : D true true = (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
        (.inr 0) (.inr 0) := rfl
    rw [e, hp]
  refine ⟨?_, ?_⟩
  · have := congrFun (congrFun hT' (.inr true)) (.inr true)
    have e : tildeP n ((embGLP n g * M * (embGLP n g)⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr true) (.inr true) =
        ((embGLP n g * M * (embGLP n g)⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) := rfl
    rw [← e, this]
    simpa using hD
  · rw [schurP_eq, schurP_eq, hT', hM]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    congr 2

/-- The bottom-right block of `M` and of its Schur complement have the same determinant. -/
theorem det_D_schur (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hp : M (.inr 0) (.inr 0) = 1) :
    (Matrix.toBlocks₂₂ M).det = (Matrix.toBlocks₂₂ (schurP n M)).det := by
  rw [det_schur_fin n (Matrix.toBlocks₂₂ M) hp]
  congr 1

/-- If the bottom-right block has pivot `1` and is scalar, it is `1`. -/
theorem D_scalar_eq_one (n : ℕ) (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hp : M (.inr 0) (.inr 0) = 1) (a : K) (h : Matrix.toBlocks₂₂ M = a • 1) :
    Matrix.toBlocks₂₂ M = 1 := by
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.toBlocks₂₂, hp] at h00
  rw [h, ← h00]; simp

end CFSG.LeanEval.Ore
