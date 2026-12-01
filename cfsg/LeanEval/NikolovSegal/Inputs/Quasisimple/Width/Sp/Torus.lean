module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.Sp.Radical

/-!
# The torus element `h₁(δ) = d(diag(δ,1,…,1))` has bounded width (node `wSp-torus`)

* `|K| ≥ 4`: `h(δ) = u(x₁) l(y₁) u(x₂) l(y₂) u(x₃)` in `SL_2`, and every `u(x)`, `l(y)` is a single
  commutator in `Sp` (`[h(α), u(x/(α²-1))]`, `α² ≠ 1`; or use `isCommProd_uSp`).  Hence width ≤ 6.
* `|K| = 2`: `δ = 1`.  `|K| = 3`: `δ = ±1`, and `h(-1) = [i, j]` with `i = [[0,-1],[1,0]]`,
  `j = [[1,1],[1,-1]]` (`Q₈` in `SL_2(F₃)`).
-/

public section

namespace NikolovSegal.Quasisimple.Width.Sp

open Matrix CFSG.Open

variable {n : ℕ} {K : Type} [Field K]

/-- `diag(1,…,δ,…,1)` (`δ` in position `i`). -/
@[expose] def diagGL (i : Fin n) (δ : Kˣ) : GL (Fin n) K :=
  ⟨diagonal (Function.update 1 i (δ : K)), diagonal (Function.update 1 i ((δ⁻¹ : Kˣ) : K)),
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j
      by_cases h : j = i <;> simp [h, Function.update],
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext j
      by_cases h : j = i <;> simp [h, Function.update]⟩

/-- The matrix unit `e_{ii}`. -/
@[expose] def Eii (i : Fin n) : Matrix (Fin n) (Fin n) K := Matrix.single i i 1

theorem Eii_mul (i : Fin n) : (Eii i : Matrix (Fin n) (Fin n) K) * Eii i = Eii i := by
  simp [Eii, Matrix.single_mul_single_same]

theorem Eii_transpose (i : Fin n) : (Eii i : Matrix (Fin n) (Fin n) K)ᵀ = Eii i := by
  simp [Eii, Matrix.transpose_single]

theorem smul_Eii_transpose (i : Fin n) (c : K) : (c • Eii i : Matrix (Fin n) (Fin n) K)ᵀ =
    c • Eii i := by
  rw [transpose_smul, Eii_transpose]

theorem diagGL_coe (i : Fin n) (δ : Kˣ) :
    ((diagGL i δ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 + ((δ : K) - 1) • Eii i := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = i
    · subst ha; simp [diagGL, Eii, Matrix.single_apply]
    · have hia : i ≠ a := fun h => ha h.symm
      simp [diagGL, Eii, Matrix.single_apply, ha, hia, Function.update, diagonal_apply]
  · simp [diagGL, Eii, Matrix.single_apply, hab, diagonal_apply]
    intro h1 h2; exact absurd (h1.symm.trans h2) hab

theorem torus_formula (i : Fin n) (δ : Kˣ) :
    dSp (diagGL i δ) =
      uSp ((δ : K) • Eii i) (smul_Eii_transpose i _) *
        lSp (-((δ⁻¹ : Kˣ) : K) • Eii i) (smul_Eii_transpose i _) *
      uSp (((δ : K) - 1) • Eii i) (smul_Eii_transpose i _) *
        lSp ((1 : K) • Eii i) (smul_Eii_transpose i _) *
      uSp ((-1 : K) • Eii i) (smul_Eii_transpose i _) := by
  apply mat_injective
  have hE := Eii_mul (K := K) i
  have hu : ∀ c : K, mat (uSp (c • Eii i) (smul_Eii_transpose i c)) =
    fromBlocks 1 (c • Eii i) 0 1 :=
    fun c => rfl
  have hl : ∀ c : K, mat (lSp (c • Eii i) (smul_Eii_transpose i c)) =
    fromBlocks 1 0 (c • Eii i) 1 :=
    fun c => rfl
  have hinv : (diagGL i δ)⁻¹ = diagGL i δ⁻¹ := Units.ext rfl
  simp only [mat_mul, hu, hl, mat_dSp]
  rw [hinv, diagGL_coe, diagGL_coe]
  simp only [fromBlocks_multiply, fromBlocks_inj, transpose_add, transpose_one, transpose_smul,
    Eii_transpose]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, hE, smul_smul, Matrix.zero_mul, Matrix.mul_zero, smul_add, zero_add, add_zero]
  have hδ : ((δ : Kˣ) : K) ≠ 0 := δ.ne_zero
  rw [Units.val_inv_eq_inv_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> match_scalars <;> field_simp <;> ring

theorem isCommProd_dSp_diagGL [Finite K] (hn : SingerOK n K) (i : Fin n) (δ : Kˣ) :
    IsCommProd 5 (dSp (diagGL i δ)) := by
  rw [torus_formula]
  exact (((((isCommProd_uSp hn _ _).mul (isCommProd_lSp hn _ _)).mul (isCommProd_uSp hn _ _)).mul
    (isCommProd_lSp hn _ _)).mul (isCommProd_uSp hn _ _))

end NikolovSegal.Quasisimple.Width.Sp
