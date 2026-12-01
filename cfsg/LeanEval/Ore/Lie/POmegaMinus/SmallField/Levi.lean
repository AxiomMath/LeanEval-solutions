module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import LeanEval.Ore.Lie.POmegaOdd.Weak
public import LeanEval.Ore.Lie.POmegaMinus.Stable

/-!
# Ω⁻ Levi factor `Lev(GL_m)` and parabolic radicals `Q^±` (definitions)

Adapted from `POmegaOdd/SMALL_PROOF.md`.  `V = E ⊕ F ⊕ A`, `E = ⟨eᵢ⟩`, `F = ⟨fᵢ⟩` maximal isotropic (dim m),
`A` the anisotropic plane `x² + b x y + c y²` (coordinates `Sum.inr (Sum.inr 0/1)`).
`Lev(P) = diag(P, P^{-T}, I₂)` for `P ∈ GL_m(K)`.  `Q⁺ = Q(E)` (fixes `E` pointwise, trivial on `V/E^⊥`,
det 1; order `q^{m(m-1)/2 + 2m}`, weights `λᵢλⱼ` (i<j) on `∧²E` and `λᵢ` (twice, `Hom(A,E)`) for `Lev(diag λ)`),
`Q⁻` likewise for `F`.  Weakly regular `s` (no eigenvalue 1, no `λᵢλⱼ = 1`, i≠j) ⇒ `Lev(s)` regular on `Q^±`.
Sorried inputs: B `regular_Qs`, C `big_cell`, `det_sq_of_cell` (spinor norm / Dickson), `lev_mem_omega`,
D `gl_factor`; all of these have exact odd-dimensional analogues in `POmegaOdd/Small.lean`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- `diag(A, B, I₂)` on `E ⊕ F ⊕ A`. -/
@[expose] def levMat (A B : Matrix (Fin m) (Fin m) K) : Matrix (Idx m) (Idx m) K :=
  fun a b => match a, b with
  | .inl i, .inl j => A i j
  | .inr (.inl i), .inr (.inl j) => B i j
  | .inr (.inr i), .inr (.inr j) => (1 : Matrix (Fin 2) (Fin 2) K) i j
  | _, _ => 0

theorem levMat_mul (A B A' B' : Matrix (Fin m) (Fin m) K) :
    levMat A B * levMat A' B' = levMat (A * A') (B * B') := by
  ext a b
  rcases a with i | i | i <;> rcases b with j | j | j <;>
    simp [levMat, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem levMat_one : levMat (1 : Matrix (Fin m) (Fin m) K) 1 = 1 := by
  ext a b
  rcases a with i | i | i <;> rcases b with j | j | j <;>
    simp [levMat, Matrix.one_apply]

/-- `Lev(A) = diag(A, A^{-T}, I₂)`. -/
@[expose] noncomputable def lev (A : GL (Fin m) K) : GL (Idx m) K :=
  ⟨levMat (A : Matrix _ _ K) ((A⁻¹ : GL (Fin m) K) : Matrix _ _ K)ᵀ,
   levMat ((A⁻¹ : GL (Fin m) K) : Matrix _ _ K) (A : Matrix _ _ K)ᵀ, by
    rw [levMat_mul, ← Matrix.transpose_mul]
    simp [levMat_one], by
    rw [levMat_mul, ← Matrix.transpose_mul]
    simp [levMat_one]⟩

/-- `Lev` is a homomorphism. -/
@[expose] noncomputable def levHom : GL (Fin m) K →* GL (Idx m) K where
  toFun := lev
  map_one' := by ext1; simp [lev, levMat_one]
  map_mul' A B := by
    ext1
    change levMat _ _ = levMat _ _ * levMat _ _
    rw [levMat_mul]
    congr 1
    simp [_root_.mul_inv_rev, Matrix.transpose_mul]

theorem lev_mem_iso (b c : K) (A : GL (Fin m) K) : lev A ∈ Iso m K b c := by
  refine Subgroup.subset_closure fun v => ?_
  have h1 : ∀ i : Fin m, (Matrix.mulVec (lev A : Matrix (Idx m) (Idx m) K) v) (.inl i) =
      (Matrix.mulVec (A : Matrix (Fin m) (Fin m) K) (fun j => v (.inl j))) i := by
    intro i
    simp [lev, levMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h2 : ∀ i : Fin m, (Matrix.mulVec (lev A : Matrix (Idx m) (Idx m) K) v) (.inr (.inl i)) =
      (Matrix.mulVec ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ (fun j => v (.inr (.inl j)))) i := by
    intro i
    simp [lev, levMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h3 : ∀ j : Fin 2, (Matrix.mulVec (lev A : Matrix (Idx m) (Idx m) K) v) (.inr (.inr j)) =
      v (.inr (.inr j)) := by
    intro j
    simp [lev, levMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_two]
  simp only [Q, CFSG.MatrixModel.minusQuadCore, h1, h2, h3]
  have key : (Matrix.mulVec (A : Matrix (Fin m) (Fin m) K) (fun j => v (.inl j))) ⬝ᵥ
      (Matrix.mulVec ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ (fun j => v (.inr (.inl j)))) =
    (fun j => v (.inl j)) ⬝ᵥ (fun j => v (.inr (.inl j))) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    simp
  simp only [dotProduct] at key
  rw [key]

/-- Rank of a coordinate relative to the side `s` (`false`: `E` is the fixed side, `true`: `F`):
side coordinates have rank 0, the anisotropic plane rank 1, the opposite side rank 2. -/
@[expose] def rk (m : ℕ) (s : Bool) : Idx m → ℕ
  | .inl _ => if s then 2 else 0
  | .inr (.inl _) => if s then 0 else 2
  | .inr (.inr _) => 1

/-- `g - 1` is supported strictly above the block diagonal for the ranks `rk s`. -/
@[expose] def TriR (m : ℕ) (s : Bool) (g : Matrix (Idx m) (Idx m) K) : Prop :=
  ∀ a b, rk m s b ≤ rk m s a → g a b = if a = b then 1 else 0

theorem TriR.mul {s : Bool} {g h : Matrix (Idx m) (Idx m) K} (hg : TriR m s g) (hh : TriR m s h) :
    TriR m s (g * h) := by
  intro a b hab
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [hg a a le_rfl, hh a b hab]; simp
  · intro k _ hk
    by_cases hka : rk m s k ≤ rk m s a
    · rw [hg a k hka, if_neg (Ne.symm hk)]; simp
    · have hkb : rk m s b ≤ rk m s k := by omega
      have : k ≠ b := fun e => by subst e; omega
      rw [hh k b hkb, if_neg this]; simp
  · simp

/-- Unipotent radical of the stabiliser of the maximal isotropic subspace of side `s`
(`false`: `Q⁺ = Q(E)`, `true`: `Q⁻ = Q(F)`): isometries `g` with `g - 1` supported strictly above the
block diagonal (side, anisotropic plane, opposite side), including the identity on the plane block. -/
@[expose] noncomputable def Qs (m : ℕ) (K : Type) [Field K] (b c : K) (s : Bool) :
    Subgroup (GL (Idx m) K) :=
  Iso m K b c ⊓
  { carrier := {g | TriR m s (g : Matrix (Idx m) (Idx m) K) ∧
        TriR m s ((g⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K)}
    one_mem' := ⟨fun a b _ => by simp [Matrix.one_apply], fun a b _ => by simp [Matrix.one_apply]⟩
    mul_mem' := fun {g h} hg hh => ⟨by simpa using hg.1.mul hh.1,
      by simpa using hh.2.mul hg.2⟩
    inv_mem' := fun {g} hg => ⟨hg.2, by simpa using hg.1⟩ }




end CFSG.LeanEval.Ore.OmegaMinus
