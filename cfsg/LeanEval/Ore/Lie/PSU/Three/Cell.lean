module

public import LeanEval.Ore.Lie.PSU.Three.Borel
public import LeanEval.Ore.Lie.PSU.Three.EG

/-!
# PSU_3: the big cell

`eg_cell`: for regular `l`, every element `x * (wG * y * wG)` with `x, y` in the Borel-type subgroup `Qsub` is a commutator in `SU_3` (Ellers–Gordeev, via `eg_generic`).
-/

public section

namespace CFSG.LeanEval.Ore.SU3

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} (hσσ : ∀ x, σ (σ x) = x)

theorem wG_mul_self : (wG : GL (Fin 3) K) * wG = 1 := by
  apply Units.ext
  change (wM : Matrix (Fin 3) (Fin 3) K) * wM = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wM, Matrix.mul_apply, Fin.sum_univ_three]

include hσσ in
theorem wG_dG {l : K} (hl : l ≠ 0) :
    (wG : GL (Fin 3) K) * (dG σ l hl)⁻¹ * wG = dG σ (σ l) (σ_ne_zero σ hl) := by
  have hl' := σ_ne_zero σ hl
  have h1 : dG σ l hl * (wG * dG σ (σ l) hl' * wG) = 1 := by
    apply Units.ext
    change dM σ l * (wM * dM σ (σ l) * wM) = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dM, wM, Matrix.mul_apply, Fin.sum_univ_three, hσσ] <;> field_simp
  have h2 : wG * dG σ (σ l) hl' * wG = (dG σ l hl)⁻¹ := eq_inv_of_mul_eq_one_right h1
  calc (wG : GL (Fin 3) K) * (dG σ l hl)⁻¹ * wG = wG * (wG * dG σ (σ l) hl' * wG) * wG := by
        rw [h2]
    _ = dG σ (σ l) hl' := by
        have := wG_mul_self (K := K)
        calc (wG : GL (Fin 3) K) * (wG * dG σ (σ l) hl' * wG) * wG
            = (wG * wG) * dG σ (σ l) hl' * (wG * wG) := by group
          _ = _ := by rw [this]; group

include hσσ in
theorem reg_sigma {l : K} (hr : Reg σ l) : Reg σ (σ l) := by
  refine ⟨σ_ne_zero σ hr.1, ?_, ?_⟩
  · rw [hσσ, mul_comm]; exact hr.2.1
  · rw [hσσ]
    intro h
    apply hr.2.2
    have := congrArg σ h
    simpa [hσσ] using this

include hσσ in
theorem eg_cell [Finite K] {l : K} (hr : Reg σ l) :
    ∀ x ∈ Qsub σ hσσ, ∀ y ∈ Qsub σ hσσ,
      IsCommIn (SU σ (Jm : Matrix (Fin 3) (Fin 3) K)) (x * (wG * y * wG)) := by
  refine eg_generic (SU σ Jm) (Qsub σ hσσ) (Q_le_SU hσσ) wG (dG σ l hr.1)
    (dG σ (σ l) (σ_ne_zero σ hr.1)) (wG_mem hσσ) wG_mul_self (dG_mem hσσ hr.1)
    (wG_dG hσσ hr.1).symm (fun x hx => dG_conj_Q hσσ hr.1 hx) (conj_surj hσσ hr)
    ?_
  exact conj_surj hσσ (reg_sigma hσσ hr)

end CFSG.LeanEval.Ore.SU3
