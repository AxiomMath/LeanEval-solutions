module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.TransvComm

public section

namespace CFSG.LeanEval.Ore

open Matrix Module Kronecker

namespace F3Refl

variable {K : Type} [Field K]

/-- the quaternion-type pair in `SL₂(F₃)` -/
def I2 : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]
def J2 : Matrix (Fin 2) (Fin 2) K := !![1, 1; 1, -1]

theorem IJ : (I2 : Matrix (Fin 2) (Fin 2) K) * J2 = (-1) * (J2 * I2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [I2, J2, Matrix.mul_apply, Fin.sum_univ_two]

theorem detI : (I2 : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  simp [I2, Matrix.det_fin_two]

theorem detJ (hc : (3 : K) = 0) : (J2 : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  simp only [J2, Matrix.det_fin_two_of]
  linear_combination (-1 : K) * hc

variable (m : ℕ)

/-- Index type `Unit ⊕ (Fin m × Fin 2)`: one distinguished coordinate plus `m` blocks of size two. -/
abbrev ι := Unit ⊕ (Fin m × Fin 2)

def blk (B : Matrix (Fin 2) (Fin 2) K) : Matrix (ι m) (ι m) K :=
  Matrix.fromBlocks 1 0 0 ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ B)

def Dm : Matrix (ι m) (ι m) K := Matrix.fromBlocks 1 0 0 ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (-1))

theorem blk_mul (A B : Matrix (Fin 2) (Fin 2) K) : blk m A * blk m B = blk m (A * B) := by
  simp only [blk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem Dm_mul (A : Matrix (Fin 2) (Fin 2) K) : Dm m * blk m A = blk m (-A) := by
  simp only [Dm, blk, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp

theorem comm_eq : blk m (I2 : Matrix (Fin 2) (Fin 2) K) * blk m J2 = Dm m * (blk m J2 * blk m I2) := by
  rw [blk_mul, blk_mul, Dm_mul, IJ]; simp

theorem det_blk (B : Matrix (Fin 2) (Fin 2) K) : (blk m B).det = B.det ^ m := by
  simp [blk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_kronecker]


theorem core [Fintype K] (hK : Fintype.card K = 3) (g : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K)
    (hdet : g.det = 1) (u w : Fin (2 * m + 1) → K) (hu : u ≠ 0)
    (hg : g + 1 = vecMulVec u w) :
    ∃ x y : Matrix.SpecialLinearGroup (Fin (2 * m + 1)) K, 
      (⟨g, hdet⟩ : Matrix.SpecialLinearGroup (Fin (2 * m + 1)) K) = x * y * x⁻¹ * y⁻¹ := by
  have hc : (3 : K) = 0 := by
    have := card_nsmul_eq_zero (G := K) (x := 1)
    rw [hK] at this; simpa using this
  have hg' : g = -(1 + vecMulVec u (-w)) := by
    have : vecMulVec u (-w) = -vecMulVec u w := by ext i j; simp
    rw [this, ← hg]; abel
  have hwu : w ⬝ᵥ u = -1 := by
    have h1 := hdet
    rw [hg', Matrix.det_neg, det_one_add_vecMulVec, Fintype.card_fin] at h1
    have : (-1 : K) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    rw [this, neg_dotProduct] at h1
    linear_combination h1 + hc
  let φ : (Fin (2 * m + 1) → K) →ₗ[K] K :=
    { toFun := fun x => w ⬝ᵥ x
      map_add' := fun x y => dotProduct_add _ _ _
      map_smul' := fun c x => by simp [dotProduct_smul] }
  let W := LinearMap.ker φ
  let e : K × W →ₗ[K] (Fin (2 * m + 1) → K) :=
    (LinearMap.toSpanSingleton K _ u).coprod W.subtype
  have hinj : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, x⟩ hx
    have h1 : a • u + (x : Fin (2 * m + 1) → K) = 0 := by simpa [e] using hx
    have h2 : φ (a • u + (x : Fin (2 * m + 1) → K)) = 0 := by rw [h1]; simp
    have hx0 : φ x = 0 := x.2
    rw [map_add, hx0, map_smul] at h2
    have ha : a = 0 := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, add_zero] at h2
      rw [hwu] at h2; simpa using h2
    subst ha
    simp at h1
    ext1 <;> simp [h1]
  have hsurj : Function.Surjective e := by
    intro z
    refine ⟨(-(w ⬝ᵥ z), ⟨z - (-(w ⬝ᵥ z)) • u, ?_⟩), ?_⟩
    · show w ⬝ᵥ (z - (-(w ⬝ᵥ z)) • u) = 0
      rw [dotProduct_sub, dotProduct_smul, hwu]; simp
    · simp [e]
  let eL := LinearEquiv.ofBijective e ⟨hinj, hsurj⟩
  have hW : finrank K W = m * 2 := by
    have := eL.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at this
    omega
  let bW : Basis (Fin m × Fin 2) K W :=
    (Module.finBasisOfFinrankEq K W hW).reindex finProdFinEquiv.symm
  let b : Basis (ι m) K (Fin (2 * m + 1) → K) :=
    (Basis.prod (Basis.singleton Unit K) bW).map eL
  have hb1 : b (Sum.inl ()) = u := by
    simp only [b, Basis.map_apply, Basis.prod_apply, Sum.elim_inl]
    change e (_, _) = u
    simp [e]
  have hb2 : ∀ p, b (Sum.inr p) = (bW p : Fin (2 * m + 1) → K) := by
    intro p
    simp only [b, Basis.map_apply, Basis.prod_apply, Sum.elim_inr]
    change e (_, _) = _
    simp [e]
  have hgu : g.mulVec u = u := by
    have : g = vecMulVec u w - 1 := by rw [← hg]; abel
    rw [this, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hwu]
    simp
    have h3 : (3 : K) • u = 0 := by rw [hc, zero_smul]
    linear_combination (norm := module) (-1 : K) • h3
  have hgW : ∀ x : W, g.mulVec (x : Fin (2 * m + 1) → K) = -(x : Fin (2 * m + 1) → K) := by
    intro x
    have hx : w ⬝ᵥ (x : Fin (2 * m + 1) → K) = 0 := x.2
    have : g = vecMulVec u w - 1 := by rw [← hg]; abel
    rw [this, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hx]
    simp
  have hD : Matrix.toLin b b (Dm m) = Matrix.toLin' g := by
    apply b.ext
    intro i
    rw [Matrix.toLin_self, Matrix.toLin'_apply]
    rcases i with ⟨⟩ | p
    · rw [hb1, hgu]
      simp [Dm, Fintype.sum_sum_type, hb1]
    · rw [hb2, hgW]
      simp [Dm, Fintype.sum_sum_type, hb2, Matrix.kroneckerMap_apply, Matrix.one_apply]
      refine (Finset.sum_eq_single p ?_ (by simp)).trans (by simp)
      intro q _ hq
      split_ifs with h2 h1
      · exact absurd (Prod.ext h1 h2) hq
      · rfl
      · rfl
  let Φ : Matrix (ι m) (ι m) K ≃ₐ[K] Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K :=
    (Matrix.toLinAlgEquiv b).trans LinearMap.toMatrixAlgEquiv'
  have hΦD : Φ (Dm m) = g := by
    show LinearMap.toMatrix' (Matrix.toLin b b (Dm m)) = g
    rw [hD, LinearMap.toMatrix'_toLin']
  have hΦdet : ∀ A, (Φ A).det = A.det := by
    intro A
    show (LinearMap.toMatrix' (Matrix.toLin b b A)).det = A.det
    rw [LinearMap.det_toMatrix', LinearMap.det_toLin]
  let x : Matrix.SpecialLinearGroup (Fin (2 * m + 1)) K :=
    ⟨Φ (blk m I2), by rw [hΦdet, det_blk, detI]; simp⟩
  let y : Matrix.SpecialLinearGroup (Fin (2 * m + 1)) K :=
    ⟨Φ (blk m J2), by rw [hΦdet, det_blk, detJ hc]; simp⟩
  refine ⟨x, y, ?_⟩
  let G : Matrix.SpecialLinearGroup (Fin (2 * m + 1)) K := ⟨g, hdet⟩
  have key : G * (y * x) = x * y := by
    apply Subtype.ext
    show g * (Φ (blk m J2) * Φ (blk m I2)) = Φ (blk m I2) * Φ (blk m J2)
    rw [← hΦD, ← map_mul, ← map_mul, ← map_mul, ← comm_eq]
  show G = _
  calc G = G * (y * x) * (y * x)⁻¹ := by group
    _ = _ := by rw [key]; group

end F3Refl

end CFSG.LeanEval.Ore
