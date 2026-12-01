module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Field

/-!
# ³D₄(3): `Q3FpfM` for matrices over `F₃` by an explicit inverse

For `Mz` over `ZMod 3` with `(Mz ⊗ Mz ⊗ Mz - 1) * X = 1` (checked by `decide`), every matrix `M` over a
field `K` of characteristic `3` with entries `f (Mz i j)` satisfies `Q3FpfM σ M` for every `σ`
(the Frobenius twists fix the prime field).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open Matrix
open scoped Kronecker

/-- flat index of `(Fin 2 × Fin 2) × Fin 2` -/
@[expose] def idx8 (i : (Fin 2 × Fin 2) × Fin 2) : ℕ := 4 * i.1.1.val + 2 * i.1.2.val + i.2.val

/-- the `8 × 8` matrix with the given row-major entries -/
@[expose] def mat8 (l : List ℕ) : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) (ZMod 3) :=
  Matrix.of fun i j => ((l.getD (8 * idx8 i + idx8 j) 0 : ℕ) : ZMod 3)

theorem q3Fpf_of_inv {K : Type} [Field K] [CharP K 3] (σ : K →+* K) (Mz : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (X : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) (ZMod 3))
    (hX : ((Mz ⊗ₖ Mz) ⊗ₖ Mz - 1) * X = 1) {M : Matrix (Fin 2) (Fin 2) K}
    (hM : M = Mz.map (ZMod.castHom (dvd_refl 3) K)) : Q3FpfM σ M := by
  set f : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K with hf
  have hσf : σ.comp f = f := RingHom.ext_zmod _ _
  have h1 : M.map σ = M := by
    rw [hM, Matrix.map_map]
    have : (σ ∘ f : ZMod 3 → K) = f := by
      funext x; exact DFunLike.congr_fun hσf x
    rw [show (σ ∘ ⇑f) = ⇑f from this]
  unfold Q3FpfM
  rw [h1, h1, hM]
  have hmap : ((Mz.map f ⊗ₖ Mz.map f) ⊗ₖ Mz.map f - 1 : Matrix _ _ K) =
      ((Mz ⊗ₖ Mz) ⊗ₖ Mz - 1).map f := by
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply]
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  intro h
  have h0 : ((Mz ⊗ₖ Mz) ⊗ₖ Mz - 1).det = 0 := (map_eq_zero f).1 h
  have := congrArg Matrix.det hX
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- the four matrices of the degenerate-core witnesses -/
@[expose] def lc1 : List ℕ := [2, 0, 0, 1, 0, 1, 1, 1, 0, 2, 2, 0, 2, 0, 2, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 0, 2, 1, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 1, 1, 0, 1, 2, 0, 2, 2, 0, 1, 1, 0, 2, 0, 2, 2, 0, 2, 1, 1, 0, 1, 0, 0, 2]
@[expose] def ld1 : List ℕ := [2, 0, 0, 1, 0, 1, 1, 2, 0, 2, 2, 0, 2, 0, 1, 1, 0, 2, 2, 0, 2, 1, 0, 1, 1, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 1, 2, 0, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 2, 0, 2, 0, 2, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2]
@[expose] def lc2 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 1, 0, 2, 1, 1, 0, 1, 1, 2, 2, 1, 1, 0, 1, 0, 0, 2, 0, 1, 1, 1, 0, 1, 2, 1, 1, 2, 1, 0, 0, 2, 1, 1, 1, 1, 2, 0, 2, 1, 1, 0, 1, 0, 0, 2]
@[expose] def ld2 : List ℕ := [0, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0, 1, 0, 2, 2, 0, 1, 0, 0, 1, 2, 0, 2, 2, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 2, 0, 0, 0, 2, 2, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0, 0, 2, 2, 2, 0, 2, 0, 0, 0]

theorem chk_c1 : (((!![-1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ⊗ₖ !![-1, 1; -1, -1]) ⊗ₖ
    !![-1, 1; -1, -1] - 1) * mat8 lc1 = 1 := by
  decide +kernel
theorem chk_d1 : (((!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ⊗ₖ !![-1, -1; 1, -1]) ⊗ₖ
    !![-1, -1; 1, -1] - 1) * mat8 ld1 = 1 := by
  decide +kernel
theorem chk_c2 : (((!![0, 1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ⊗ₖ !![0, 1; 1, -1]) ⊗ₖ
    !![0, 1; 1, -1] - 1) * mat8 lc2 = 1 := by
  decide +kernel
theorem chk_d2 : (((!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)) ⊗ₖ !![1, -1; 1, 1]) ⊗ₖ
    !![1, -1; 1, 1] - 1) * mat8 ld2 = 1 := by
  decide +kernel

variable {K : Type} [Field K] [CharP K 3] (σ : K →+* K)

theorem f_neg_one : (ZMod.castHom (dvd_refl 3) K) (-1 : ZMod 3) = -1 := by
  exact (map_neg (ZMod.castHom (dvd_refl 3) K) (1 : ZMod 3)).trans (by rw [map_one])

theorem three_eq : (3 : K) = 0 := by
  have := CharP.cast_eq_zero K 3; simpa using this

theorem fpfM_c1 : Q3FpfM σ (!![-1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) K) :=
  q3Fpf_of_inv σ _ _ chk_c1 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, -ZMod.castHom_apply, f_neg_one])
theorem fpfM_d1 : Q3FpfM σ (!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) K) :=
  q3Fpf_of_inv σ _ _ chk_d1 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, -ZMod.castHom_apply, f_neg_one])
theorem fpfM_c2 : Q3FpfM σ (!![0, 1; 1, -1] : Matrix (Fin 2) (Fin 2) K) :=
  q3Fpf_of_inv σ _ _ chk_c2 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, -ZMod.castHom_apply, f_neg_one])
theorem fpfM_d2 : Q3FpfM σ (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) K) :=
  q3Fpf_of_inv σ _ _ chk_d2 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, -ZMod.castHom_apply, f_neg_one])

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
