module

public import LeanEval.Ore.Lie.PSU.Three.Model

/-!
# PSU_3: explicit elements

The generators `uG`, `wG`, `dG` of `SU_3(q)` as elements of `GL₃`, with determinant computations and membership proofs.
-/

public section

namespace CFSG.LeanEval.Ore.SU3

open Matrix

variable {K : Type} [Field K] (σ : K →+* K)

@[expose] def Jm : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

@[expose] def uM (a b : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, b; 0, 1, -σ a; 0, 0, 1]

@[expose] def wM : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 0, -1, 0; 1, 0, 0]

@[expose] def dM (l : K) : Matrix (Fin 3) (Fin 3) K :=
  !![l, 0, 0; 0, σ l / l, 0; 0, 0, (σ l)⁻¹]

/-- `(a, b)` parametrises a unipotent element. -/
@[expose] def Valid (a b : K) : Prop := b + σ b + a * σ a = 0

@[expose] noncomputable def mkGL (M : Matrix (Fin 3) (Fin 3) K) (h : M.det = 1) : GL (Fin 3) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [h]; exact one_ne_zero)

theorem coe_mkGL (M : Matrix (Fin 3) (Fin 3) K) (h : M.det = 1) :
    ((mkGL M h : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = M := rfl

theorem det_uM (a b : K) : (uM σ a b).det = 1 := by
  simp [uM, Matrix.det_fin_three]

theorem det_wM : (wM : Matrix (Fin 3) (Fin 3) K).det = 1 := by
  simp [wM, Matrix.det_fin_three]

theorem σ_ne_zero (σ : K →+* K) {l : K} (hl : l ≠ 0) : σ l ≠ 0 := (map_ne_zero σ).2 hl

theorem det_dM {l : K} (hl : l ≠ 0) : (dM σ l).det = 1 := by
  have hl' := σ_ne_zero σ hl
  simp [dM, Matrix.det_fin_three]
  field_simp

@[expose] noncomputable def uG (a b : K) : GL (Fin 3) K := mkGL (uM σ a b) (det_uM σ a b)
@[expose] noncomputable def wG : GL (Fin 3) K := mkGL wM det_wM
@[expose] noncomputable def dG (l : K) (hl : l ≠ 0) : GL (Fin 3) K :=
  mkGL (dM σ l) (det_dM σ hl)

variable {σ}
variable (hσσ : ∀ x, σ (σ x) = x)

include hσσ in
theorem uG_mem {a b : K} (h : Valid σ a b) : uG σ a b ∈ SU σ Jm := by
  have h' : b + σ b + a * σ a = 0 := h
  refine ⟨?_, det_uM σ a b⟩
  change adj σ (uM σ a b) * Jm * uM σ a b = Jm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, uM, Jm, Matrix.mul_apply, Fin.sum_univ_three, hσσ] <;>
    first | done | linear_combination h'

include hσσ in
theorem wG_mem : wG ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K) := by
  refine ⟨?_, det_wM⟩
  change adj σ wM * Jm * wM = Jm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, wM, Jm, Matrix.mul_apply, Fin.sum_univ_three]

include hσσ in
theorem dG_mem {l : K} (hl : l ≠ 0) : dG σ l hl ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K) := by
  have hl' := σ_ne_zero σ hl
  refine ⟨?_, det_dM σ hl⟩
  change adj σ (dM σ l) * Jm * dM σ l = Jm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, dM, Jm, Matrix.mul_apply, Fin.sum_univ_three, hσσ] <;>
    first | done | (field_simp; done) | skip

theorem uG_mul (a b a' b' : K) :
    uG σ a b * uG σ a' b' = uG σ (a + a') (b + b' - a * σ a') := by
  apply Units.ext
  change uM σ a b * uM σ a' b' = uM σ (a + a') (b + b' - a * σ a')
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem uG_zero : uG σ 0 0 = (1 : GL (Fin 3) K) := by
  apply Units.ext
  change uM σ 0 0 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uM]

include hσσ in
theorem uG_mul_neg {a b : K} (h : Valid σ a b) : uG σ a b * uG σ (-a) (σ b) = 1 := by
  have h' : b + σ b + a * σ a = 0 := h
  rw [uG_mul, ← uG_zero (σ := σ)]
  congr 1
  · ring
  · simp [hσσ]; linear_combination h'

end CFSG.LeanEval.Ore.SU3
