module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.ComplementRho
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.AmpleExists

set_option maxSynthPendingDepth 3

/-!
# C1, step 3: `ρ` is onto the translates, hence `A(L) = B(L) + {ρ = 0}`; `B ∩ {ρ = 0}` is finite
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Complement

variable {L : Type u} [Field L] [IsAlgClosed L] {A B : Ob L} [GrpObj A] [IsCommMonObj A]
  [IsAbelianVariety L A] [GrpObj B] [IsCommMonObj B] [IsAbelianVariety L B]

/-- (C-c.2) `ρ x` is `ρ (b ≫ i)` for some rational `b ∈ B`. -/
theorem exists_rho_eq (i : B ⟶ A) [IsMonHom i] (hi : IsClosedImmersion i.left) (N : LineBundle A)
    (hN : N.IsAmple) (x : 𝟙_ (Ob L) ⟶ A) :
    ∃ b : 𝟙_ (Ob L) ⟶ B, rho i N x = rho i N (b ≫ i) := by
  haveI := hi
  obtain ⟨R, hRcls, hRinv⟩ := exists_lineBundle_rho i N x
  obtain ⟨y, hy⟩ := exists_eq_translate_sub (N.pullback i)
    (LineBundle.isAmple_pullback_of_isClosedImmersion i N hN) R hRinv
  exact ⟨y, by rw [← hRcls, hy, rho_comp]⟩

/-- Every rational point of `A` is `(b ≫ i) * z` with `ρ z = 0`. -/
theorem exists_mul_rho_eq_zero (i : B ⟶ A) [IsMonHom i] (hi : IsClosedImmersion i.left)
    (N : LineBundle A) (hN : N.IsAmple) (x : 𝟙_ (Ob L) ⟶ A) :
    ∃ (b : 𝟙_ (Ob L) ⟶ B) (z : 𝟙_ (Ob L) ⟶ A), rho i N z = 0 ∧ x = b ≫ i * z := by
  obtain ⟨b, hb⟩ := exists_rho_eq i hi N hN x
  refine ⟨b, (b ≫ i)⁻¹ * x, ?_, by simp⟩
  rw [rho_mul, rho_inv, hb]
  abel

/-- `B ∩ {ρ = 0} ⊆ K(i^*N)` is finite. -/
theorem finite_rho_eq_zero (i : B ⟶ A) [IsMonHom i] (hi : IsClosedImmersion i.left)
    (N : LineBundle A) (hN : N.IsAmple) :
    {b : 𝟙_ (Ob L) ⟶ B | rho i N (b ≫ i) = 0}.Finite := by
  haveI := hi
  refine (kernelL_finite B (N.pullback i)
    (LineBundle.isAmple_pullback_of_isClosedImmersion i N hN)).subset fun b hb => ?_
  rw [SetLike.mem_coe, mem_kernelL_iff]
  have hb' : rho i N (b ≫ i) = 0 := hb
  rw [rho_comp, sub_eq_zero] at hb'
  exact hb'

end KLOS.AV.Complement

end
