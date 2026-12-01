module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.LinearCharacters
public import CFSG.Open.StatedDefs

/-!
# Siegel unipotent elements and Levi elements of `Sp_{2r}(K)`

Elements `[[1, S], [0, 1]]` (`S` symmetric) and `diag(A, A⁻ᵀ)` (`A` invertible) of the symplectic
group `CFSG.Open.StatedSp r K`, and the induced homomorphism from an additive group of symmetric
matrices to the projective group `CFSG.Open.StatedProj (CFSG.Open.StatedSp r K)`.
-/

@[expose] public section

namespace RandomGeneration

open Matrix CFSG.Open

variable {K : Type} [Field K] {r : ℕ}

/-- The symplectic Gram matrix. -/
abbrev symJ (r : ℕ) (K : Type) [Field K] : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The Siegel unipotent element `[[1, S], [0, 1]]`. -/
def upperGL (S : Matrix (Fin r) (Fin r) K) : GL (Fin r ⊕ Fin r) K :=
  ⟨fromBlocks 1 S 0 1, fromBlocks 1 (-S) 0 1, by simp [fromBlocks_multiply],
    by simp [fromBlocks_multiply]⟩

@[simp] theorem upperGL_val (S : Matrix (Fin r) (Fin r) K) :
    (upperGL S : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) = fromBlocks 1 S 0 1 := rfl

theorem upperGL_add (S S' : Matrix (Fin r) (Fin r) K) :
    upperGL (S + S') = upperGL S * upperGL S' := by
  ext1
  simp [fromBlocks_multiply, add_comm]

theorem upperGL_zero : upperGL (0 : Matrix (Fin r) (Fin r) K) = 1 := by
  ext1
  simp

private theorem transpose_mul_inv (A : (Matrix (Fin r) (Fin r) K)ˣ) :
    (A : Matrix (Fin r) (Fin r) K)ᵀ * ((A : Matrix (Fin r) (Fin r) K)⁻¹)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, ← Matrix.coe_units_inv, A.inv_mul, transpose_one]

private theorem transpose_inv_mul (A : (Matrix (Fin r) (Fin r) K)ˣ) :
    ((A : Matrix (Fin r) (Fin r) K)⁻¹)ᵀ * (A : Matrix (Fin r) (Fin r) K)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, ← Matrix.coe_units_inv, A.mul_inv, transpose_one]

/-- The Levi element `diag(A, A⁻ᵀ)`. -/
def leviGL (A : (Matrix (Fin r) (Fin r) K)ˣ) : GL (Fin r ⊕ Fin r) K :=
  ⟨fromBlocks (A : Matrix _ _ K) 0 0 ((A⁻¹ : (Matrix (Fin r) (Fin r) K)ˣ) : Matrix _ _ K)ᵀ,
    fromBlocks ((A⁻¹ : (Matrix (Fin r) (Fin r) K)ˣ) : Matrix _ _ K) 0 0 (A : Matrix _ _ K)ᵀ,
    by
      rw [fromBlocks_multiply]
      simp [transpose_mul_inv, transpose_inv_mul]
    , by
      rw [fromBlocks_multiply]
      simp [transpose_mul_inv, transpose_inv_mul]⟩

@[simp] theorem leviGL_val (A : (Matrix (Fin r) (Fin r) K)ˣ) :
    (leviGL A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) =
      fromBlocks (A : Matrix _ _ K) 0 0 ((A⁻¹ : (Matrix (Fin r) (Fin r) K)ˣ) : Matrix _ _ K)ᵀ := rfl

theorem upperGL_mem (S : Matrix (Fin r) (Fin r) K) (hS : Sᵀ = S) :
    upperGL S ∈ StatedSp r K := by
  apply Subgroup.subset_closure
  show (fromBlocks 1 S 0 1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K)ᵀ * symJ r K *
    fromBlocks 1 S 0 1 = symJ r K
  rw [fromBlocks_transpose, hS]
  simp [fromBlocks_multiply]

theorem leviGL_mem (A : (Matrix (Fin r) (Fin r) K)ˣ) : leviGL A ∈ StatedSp r K := by
  apply Subgroup.subset_closure
  show (fromBlocks (A : Matrix _ _ K) 0 0 ((A⁻¹ : (Matrix (Fin r) (Fin r) K)ˣ) : Matrix _ _ K)ᵀ :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K)ᵀ * symJ r K * fromBlocks (A : Matrix _ _ K) 0 0
      ((A⁻¹ : (Matrix (Fin r) (Fin r) K)ˣ) : Matrix _ _ K)ᵀ = symJ r K
  rw [fromBlocks_transpose]
  simp [fromBlocks_multiply, transpose_mul_inv, transpose_inv_mul]

theorem leviGL_conj (A : (Matrix (Fin r) (Fin r) K)ˣ) (S : Matrix (Fin r) (Fin r) K) :
    leviGL A * upperGL S * (leviGL A)⁻¹ = upperGL ((A : Matrix _ _ K) * S * (A : Matrix _ _ K)ᵀ) := by
  ext1
  have hinv : ((leviGL A)⁻¹ : GL (Fin r ⊕ Fin r) K).val = fromBlocks
      ((A⁻¹ : (Matrix (Fin r) (Fin r) K)ˣ) : Matrix _ _ K) 0 0 (A : Matrix _ _ K)ᵀ := rfl
  simp only [Units.val_mul, leviGL_val, upperGL_val, hinv]
  simp [fromBlocks_multiply, transpose_mul_inv, transpose_inv_mul, Matrix.mul_assoc]

/-- The homomorphism from an additive group of symmetric matrices, `x ↦ [[1, S x], [0, 1]]`,
to the projective symplectic group. -/
noncomputable def upperHom {ι : Type*} [Fintype ι] (S : (ι → K) →+ Matrix (Fin r) (Fin r) K)
    (hS : ∀ x, (S x)ᵀ = S x) :
    Multiplicative (ι → K) →* StatedProj (StatedSp r K) where
  toFun x := QuotientGroup.mk ⟨upperGL (S (Multiplicative.toAdd x)),
    upperGL_mem _ (hS _)⟩
  map_one' := by
    show QuotientGroup.mk _ = (1 : StatedProj (StatedSp r K))
    rw [← QuotientGroup.mk_one]
    congr 1
    apply Subtype.ext
    simp [upperGL_zero]
  map_mul' x y := by
    show QuotientGroup.mk _ = QuotientGroup.mk _ * QuotientGroup.mk _
    rw [← QuotientGroup.mk_mul]
    congr 1
    apply Subtype.ext
    simp [upperGL_add]

theorem upperHom_apply {ι : Type*} [Fintype ι] (S : (ι → K) →+ Matrix (Fin r) (Fin r) K)
    (hS : ∀ x, (S x)ᵀ = S x) (x : ι → K) :
    upperHom S hS (Multiplicative.ofAdd x) =
      QuotientGroup.mk ⟨upperGL (S x), upperGL_mem _ (hS _)⟩ := rfl

theorem upperHom_injective {ι : Type*} [Fintype ι] (S : (ι → K) →+ Matrix (Fin r) (Fin r) K)
    (hS : ∀ x, (S x)ᵀ = S x) (hinj : Function.Injective S) :
    Function.Injective (upperHom S hS) := by
  intro x y h
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
  rw [upperHom_apply, upperHom_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
  have h1 : ((upperGL (S x))⁻¹ * upperGL (S y) : GL (Fin r ⊕ Fin r) K) =
      upperGL (S y - S x) := by
    have : upperGL (S x) * upperGL (S y - S x) = upperGL (S y) := by
      rw [← upperGL_add]; congr 1; abel
    rw [← this, inv_mul_cancel_left]
  have hmem : ((upperGL (S x))⁻¹ * upperGL (S y) : GL (Fin r ⊕ Fin r) K) ∈
      StatedScalars (Fin r ⊕ Fin r) K := h
  rw [h1] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h2 := congrArg (fun g : GL (Fin r ⊕ Fin r) K =>
    (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K)) hc
  have h3 : S y - S x = 0 := by
    ext i j
    have := congrFun (congrFun h2 (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.scalar, Matrix.diagonal] using this.symm
  have h4 : S x = S y := (sub_eq_zero.mp h3).symm
  rw [hinj h4]

/-- The image in the projective group of the Levi element `diag(A, A⁻ᵀ)`. -/
noncomputable def leviProj (A : (Matrix (Fin r) (Fin r) K)ˣ) : StatedProj (StatedSp r K) :=
  QuotientGroup.mk ⟨leviGL A, leviGL_mem A⟩

/-- Conjugation by a Levi element acts on the Siegel unipotent group through `S ↦ A S Aᵀ`. -/
theorem leviProj_conj {ι : Type*} [Fintype ι] (S : (ι → K) →+ Matrix (Fin r) (Fin r) K)
    (hS : ∀ x, (S x)ᵀ = S x) (A : (Matrix (Fin r) (Fin r) K)ˣ) (T : Matrix ι ι K)
    [DecidableEq ι] (h : ∀ x, (A : Matrix _ _ K) * S x * (A : Matrix _ _ K)ᵀ = S (T *ᵥ x))
    (x : ι → K) :
    leviProj A * upperHom S hS (Multiplicative.ofAdd x) * (leviProj A)⁻¹ =
      upperHom S hS (Multiplicative.ofAdd (T *ᵥ x)) := by
  rw [upperHom_apply, upperHom_apply, leviProj, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul]
  congr 1
  apply Subtype.ext
  simp [leviGL_conj, h]

section FirstRow

variable (i0 : Fin r)

/-- Extension by zero from the indices `≠ i0` to `Fin r`. -/
def extLin : ({j : Fin r // j ≠ i0} → K) →ₗ[K] (Fin r → K) where
  toFun x i := if h : i = i0 then 0 else x ⟨i, h⟩
  map_add' x y := by funext i; by_cases h : i = i0 <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i = i0 <;> simp [h]

/-- Restriction to the indices `≠ i0`. -/
def resLin : (Fin r → K) →ₗ[K] ({j : Fin r // j ≠ i0} → K) :=
  LinearMap.funLeft K K (Subtype.val : {j : Fin r // j ≠ i0} → Fin r)

variable {i0}

@[simp] theorem extLin_apply_self (x : {j : Fin r // j ≠ i0} → K) : extLin i0 x i0 = 0 := by
  simp [extLin]

@[simp] theorem extLin_apply_ne (x : {j : Fin r // j ≠ i0} → K) (j : {j : Fin r // j ≠ i0}) :
    extLin i0 x j = x j := by
  simp [extLin, j.2]

@[simp] theorem resLin_extLin (x : {j : Fin r // j ≠ i0} → K) : resLin i0 (extLin i0 x) = x := by
  funext j
  simp [resLin, extLin, j.2]

@[simp] theorem resLin_single (c : K) : resLin i0 (Pi.single i0 c : Fin r → K) = 0 := by
  funext j
  simp [resLin, j.2]

variable (i0)

/-- The symmetric matrices `e xᵀ + x eᵀ` (`e` the `i0`-th basis vector, `x` supported off `i0`). -/
def firstRowS : ({j : Fin r // j ≠ i0} → K) →+ Matrix (Fin r) (Fin r) K where
  toFun x := vecMulVec (Pi.single i0 1) (extLin i0 x) + vecMulVec (extLin i0 x) (Pi.single i0 1)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add]
    ext i j
    simp [vecMulVec_apply]
    ring

theorem firstRowS_symm (x : {j : Fin r // j ≠ i0} → K) : (firstRowS i0 x)ᵀ = firstRowS i0 x := by
  ext i j
  simp [firstRowS, vecMulVec_apply]
  ring

theorem firstRowS_injective : Function.Injective (firstRowS (K := K) i0) := by
  intro x y h
  funext j
  have := congrFun (congrFun h i0) j
  simpa [firstRowS, vecMulVec_apply, j.2] using this

/-- The linear map `y ↦ y_{i0} e + ext(T res y)`. -/
noncomputable def blockLin (T : Matrix {j : Fin r // j ≠ i0} {j : Fin r // j ≠ i0} K) :
    (Fin r → K) →ₗ[K] (Fin r → K) :=
  (LinearMap.proj i0).smulRight (Pi.single i0 (1 : K) : Fin r → K) +
    extLin i0 ∘ₗ T.mulVecLin ∘ₗ resLin i0

variable {i0}

theorem blockLin_apply (T : Matrix {j : Fin r // j ≠ i0} {j : Fin r // j ≠ i0} K) (y : Fin r → K) :
    blockLin i0 T y = y i0 • (Pi.single i0 (1 : K) : Fin r → K) +
      extLin i0 (T *ᵥ resLin i0 y) := rfl

theorem blockLin_single (T : Matrix {j : Fin r // j ≠ i0} {j : Fin r // j ≠ i0} K) :
    blockLin i0 T (Pi.single i0 1) = Pi.single i0 1 := by
  simp [blockLin_apply]

theorem blockLin_extLin (T : Matrix {j : Fin r // j ≠ i0} {j : Fin r // j ≠ i0} K) (x) :
    blockLin i0 T (extLin i0 x) = extLin i0 (T *ᵥ x) := by
  simp [blockLin_apply]

theorem blockLin_mul (T T' : Matrix {j : Fin r // j ≠ i0} {j : Fin r // j ≠ i0} K) :
    blockLin i0 T ∘ₗ blockLin i0 T' = blockLin i0 (T * T') := by
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, blockLin_apply]
  simp [Matrix.mulVec_mulVec, map_add, Matrix.mulVec_add]

theorem blockLin_one :
    blockLin i0 (1 : Matrix {j : Fin r // j ≠ i0} {j : Fin r // j ≠ i0} K) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  funext i
  by_cases h : i = i0
  · subst h; simp [blockLin_apply]
  · simp [blockLin_apply, extLin, resLin, h, Pi.single_apply]

/-- The matrix `diag(1, T)` as a monoid homomorphism. -/
noncomputable def blockHom :
    Matrix {j : Fin r // j ≠ i0} {j : Fin r // j ≠ i0} K →* Matrix (Fin r) (Fin r) K where
  toFun T := LinearMap.toMatrix' (blockLin i0 T)
  map_one' := by rw [blockLin_one]; simp
  map_mul' T T' := by
    rw [← blockLin_mul, LinearMap.toMatrix'_comp]

theorem blockHom_mulVec (T : Matrix {j : Fin r // j ≠ i0} {j : Fin r // j ≠ i0} K) (y) :
    blockHom T *ᵥ y = blockLin i0 T y := by
  simp [blockHom]

theorem blockHom_conj (T : Matrix {j : Fin r // j ≠ i0} {j : Fin r // j ≠ i0} K) (x) :
    blockHom T * firstRowS i0 x * (blockHom T)ᵀ = firstRowS i0 (T *ᵥ x) := by
  simp only [firstRowS, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, blockHom_mulVec,
    blockLin_single, blockLin_extLin]

end FirstRow

end RandomGeneration
