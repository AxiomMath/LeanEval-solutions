module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Main
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A1.SL2

/-!
# Small Levi factors: `UH σ (Fin 1)` and `UH σ (Fin 2)` (node `lfU-small`)

For `m = 0` the Levi factor `SL_1` is trivial; for `m = 1` it is `SL_2(F)`, covered
by `sl2_stdCover`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

open Pointwise in
/-- `UH = L · P⁺ P⁻ P⁺ P⁻ P⁺ P⁻ P⁺`, with the covering numbers of the pieces. -/
theorem uh_pcov_of {F : Type} [Field F] {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) {m : ℕ}
    {L₀ Lr Lm : ℕ}
    (hLev : PCov hσ (Set.range (leviH hσ.invol : Matrix.SpecialLinearGroup (Fin (m + 1)) F →* UH σ
        (Fin (m + 1)))) L₀)
    (hP : PCov hσ (Set.range (uPl σ) : Set (UH σ (Fin (m + 1)))) Lr)
    (hM : PCov hσ (Set.range (lMi σ) : Set (UH σ (Fin (m + 1)))) Lm) :
    PCov hσ (Set.univ : Set (UH σ (Fin (m + 1)))) (L₀ + Lr + Lm + Lr + Lm + Lr + Lm + Lr) := by
  have := (((((((hLev.mul hσ hP).mul hσ hM).mul hσ hP).mul hσ hM).mul hσ hP).mul hσ hM).mul hσ hP)
  exact this.mono hσ fun g _ => uh_decomp hσ g

theorem levi_pcov_zero {F : Type} [Field F] {σ : F ≃+* F} (hσ : IsUnitaryInvolution σ) :
    PCov hσ (Set.range (leviH hσ.invol : Matrix.SpecialLinearGroup (Fin (0 + 1)) F →* UH σ
        (Fin (0 + 1)))) 0 := by
  intro π
  refine ⟨Fin.elim0, ?_⟩
  rintro _ ⟨a, rfl⟩
  refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
  have : a = 1 := by
    apply Subtype.ext
    ext i j
    have hi : i = 0 := by ext; omega
    have hj : j = 0 := by ext; omega
    subst hi hj
    have h1 := a.2
    rw [Matrix.det_succ_row_zero] at h1
    simpa [Fin.sum_univ_succ] using h1
  subst this
  simp [prodFin]

theorem std_eq_sl2Std {F : Type} [Field F] (u : Fˣ) (φ : F ≃+* F)
    (x : Matrix.SpecialLinearGroup (Fin (1 + 1)) F) :
    CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation (1 + 1) F (dU u)
      (CFSG.ComponentClassification.CatalogueBHigherLinearField.slFieldAut (Fin (1 + 1)) F φ x) =
        A1.sl2Std u φ x := by
  have h1 := CFSG.ComponentClassification.CatalogueBHigherLinearAction.toGL_slConjugation (1 + 1) F
      (dU u)
    (CFSG.ComponentClassification.CatalogueBHigherLinearField.slFieldAut (Fin (1 + 1)) F φ x)
  have h2 : Matrix.SpecialLinearGroup.toGL
      (CFSG.ComponentClassification.CatalogueBHigherLinearField.slFieldAut (Fin (1 + 1)) F φ x) =
      Matrix.GeneralLinearGroup.map (φ : F →+* F) (Matrix.SpecialLinearGroup.toGL x) :=
    CFSG.ComponentClassification.CatalogueBHigherLinearField.toGL_slFieldEquiv _ _ _
  rw [h2] at h1
  apply Subtype.ext
  rw [A1.sl2Std_matrix]
  have h3 := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F)) h1
  simp only [Units.val_mul, dU_inv_coe, dU_coe] at h3
  have h4 : ((CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation (1 + 1) F
      (dU u)
      (CFSG.ComponentClassification.CatalogueBHigherLinearField.slFieldAut (Fin (1 + 1)) F φ x) :
        Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = _ := h3
  rw [h4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, dvec, Matrix.diagonal_apply,
        Function.update_apply] <;>
    (have := u.ne_zero; field_simp)

theorem levi_pcov_one : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F →
    PCov hσ (Set.range (leviH hσ.invol : Matrix.SpecialLinearGroup (Fin (1 + 1)) F →* UH σ
        (Fin (1 + 1)))) L := by
  obtain ⟨K₀, M, hAC⟩ := A1.sl2_autCover
  refine ⟨K₀, M, fun F _ _ σ hσ hK π => ?_⟩
  set β : Fin M → MulAut (Matrix.SpecialLinearGroup (Fin 2) F) := fun l => A1.sl2Std (π l).u (π l).φ
      with hβ
  obtain ⟨a, ha⟩ := hAC F hK β
  refine ⟨fun l => leviH hσ.invol (β l (a l)), ?_⟩
  have hcov : CoverSet (Set.univ : Set (Matrix.SpecialLinearGroup (Fin 2) F)) Set.univ
      (fun l => MulAut.conj (β l (a l)) * β l) := fun g _ => by
    obtain ⟨x, hx⟩ := ha g
    refine ⟨x, fun _ => trivial, ?_⟩
    rw [hx]
    congr 1
    funext l
    congr 1
    ext y
    simp [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
  have hm := hcov.map (leviH hσ.invol)
    (β' := fun l => (MulAut.conj (leviH hσ.invol (β l (a l))) * stdAut' hσ (π l) :
      MulAut (UH σ (Fin (1 + 1)))))
    (fun l x => by
      rw [MulAut.mul_apply, MulAut.conj_apply]
      show leviH hσ.invol (β l (a l)) * stdAut hσ.invol (dU (π l).u) (π l).φ (π l).hφ
          (leviH hσ.invol x) * (leviH hσ.invol (β l (a l)))⁻¹ = _
      rw [stdAut_leviH hσ, std_eq_sl2Std]
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, hβ])
  rw [Set.image_univ] at hm
  exact hm.mono subset_rfl (Set.subset_univ _)


theorem uh_pcov_zero : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F →
    PCov hσ (Set.univ : Set (UH σ (Fin (0 + 1)))) L := by
  obtain ⟨K₁, L₁, h₁⟩ := radical_pcov
  obtain ⟨K₂, L₂, h₂⟩ := radical_minus_pcov
  refine ⟨max K₁ K₂, 0 + L₁ + L₂ + L₁ + L₂ + L₁ + L₂ + L₁, fun F _ _ σ hσ hK => ?_⟩
  exact uh_pcov_of hσ (levi_pcov_zero hσ)
    (h₁ F σ hσ (lt_of_le_of_lt (le_max_left _ _) hK) 0)
    (h₂ F σ hσ (lt_of_le_of_lt (le_max_right _ _) hK) 0)

theorem uh_pcov_one : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F →
    PCov hσ (Set.univ : Set (UH σ (Fin (1 + 1)))) L := by
  obtain ⟨K₁, L₁, h₁⟩ := radical_pcov
  obtain ⟨K₂, L₂, h₂⟩ := radical_minus_pcov
  obtain ⟨K₃, L₃, h₃⟩ := levi_pcov_one
  refine ⟨max K₁ (max K₂ K₃), L₃ + L₁ + L₂ + L₁ + L₂ + L₁ + L₂ + L₁, fun F _ _ σ hσ hK => ?_⟩
  exact uh_pcov_of hσ (h₃ F σ hσ (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hK))
    (h₁ F σ hσ (lt_of_le_of_lt (le_max_left _ _) hK) 1)
    (h₂ F σ hσ (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hK) 1)

end NikolovSegal.Quasisimple.LargeField.U
