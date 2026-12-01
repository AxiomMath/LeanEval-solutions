module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.GmProdRing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `k[x₀, x₀⁻¹] ⊗_k k[x][1/G] ≃ k[x₀,…,x_n][1/(x₀ G)]`

The ring-theoretic content of `U_{x₀ G} ≅ 𝔾_m ×_k U_G` (copy of `GmProdRing` for `x₀ G`).
-/

@[expose] public noncomputable section

universe u

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial TensorProduct

variable {k : Type u} [Field k] {n : ℕ} (G : MvPolynomial (Fin n) k)

/-- The ring `k[x_0,…,x_n][1/(x_0 G)]`. -/
abbrev RingAm := PrincipalOpenRing k (n + 1) (X 0 * liftSucc G)

theorem isUnit_X0_RingAm : IsUnit (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (X 0)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := RingAm G) (X 0 * liftSucc G)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

theorem isUnit_liftSucc_RingAm :
    IsUnit (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (liftSucc G)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := RingAm G) (X 0 * liftSucc G)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

/-- The map `k[x_0][1/x_0] → k[x_0..x_n][1/(x_0² G)]`. -/
def ringF1m : RingB1 (k := k) →ₐ[k] RingAm G :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (X 0 : MvPolynomial (Fin 1) k))
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin (n + 1)) k) (RingAm G)).comp
      (rename (fun _ => (0 : Fin (n + 1)))))
    (by
      rintro ⟨y, m, rfl⟩
      simpa using (isUnit_X0_RingAm G).pow m)

/-- The map `k[x_1..x_n][1/G] → k[x_0..x_n][1/(x_0² G)]`. -/
def ringF2m : RingB2 G →ₐ[k] RingAm G :=
  IsLocalization.liftAlgHom (M := Submonoid.powers G)
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin (n + 1)) k) (RingAm G)).comp
      (rename Fin.succ))
    (by
      rintro ⟨y, m, rfl⟩
      simpa using (isUnit_liftSucc_RingAm G).pow m)

theorem ringF1_algebraMapm (p : MvPolynomial (Fin 1) k) :
    ringF1m G (algebraMap _ _ p) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (rename (fun _ => (0 : Fin (n + 1))) p) :=
  IsLocalization.lift_eq _ _

theorem ringF2_algebraMapm (p : MvPolynomial (Fin n) k) :
    ringF2m G (algebraMap _ _ p) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (rename Fin.succ p) :=
  IsLocalization.lift_eq _ _

/-- The forward map `k[x_0,x_0⁻¹] ⊗ k[x][1/G] → k[x_0..x_n][1/(x_0² G)]`. -/
def ringPhim : RingB1 (k := k) ⊗[k] RingB2 G →ₐ[k] RingAm G :=
  Algebra.TensorProduct.lift (ringF1m G) (ringF2m G) (fun _ _ => Commute.all _ _)

/-- The polynomial map `k[x_0..x_n] → B1 ⊗ B2`. -/
def polyGm : MvPolynomial (Fin (n + 1)) k →ₐ[k] RingB1 (k := k) ⊗[k] RingB2 G :=
  aeval (Fin.cons (α := fun _ => RingB1 (k := k) ⊗[k] RingB2 G)
    (incL G (algebraMap (MvPolynomial (Fin 1) k) _ (X 0)))
    (fun i : Fin n => incR G (algebraMap (MvPolynomial (Fin n) k) _ (X i))))

theorem polyG_liftSuccm (p : MvPolynomial (Fin n) k) :
    polyGm G (liftSucc p) = incR G (algebraMap _ (RingB2 G) p) := by
  rw [algebraMap_eq_aeval (B := RingB2 G) p, polyGm, aeval_rename]
  have := MvPolynomial.comp_aeval (R := k) (S₁ := RingB2 G)
    (φ := incR G)
    (fun i => algebraMap (MvPolynomial (Fin n) k) (RingB2 G) (X i))
  rw [← AlgHom.comp_apply, this]
  exact congrArg (fun v => aeval v p) (funext fun i => Fin.cons_succ _ _ i)

theorem isUnit_polyGm : ∀ y : Submonoid.powers (X 0 * liftSucc G),
    IsUnit (polyGm G (y : MvPolynomial (Fin (n + 1)) k)) := by
  rintro ⟨y, m, rfl⟩
  have h1 : IsUnit (algebraMap (MvPolynomial (Fin 1) k) (RingB1 (k := k)) (X 0)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have h2 : IsUnit (algebraMap (MvPolynomial (Fin n) k) (RingB2 G) G) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_pow, map_mul, polyG_liftSuccm]
  refine IsUnit.pow _ (IsUnit.mul ?_ ?_)
  · have : polyGm G (X 0) = incL G (algebraMap (MvPolynomial (Fin 1) k) _ (X 0)) := by
      simp only [polyGm, aeval_X]; rfl
    rw [this]
    exact h1.map (incL G)
  · exact h2.map _

/-- The inverse map. -/
def ringPsim : RingAm G →ₐ[k] RingB1 (k := k) ⊗[k] RingB2 G :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (X 0 * liftSucc G)) (f := polyGm G)
    (isUnit_polyGm G)

theorem ringPsi_algebraMapm (p : MvPolynomial (Fin (n + 1)) k) :
    ringPsim G (algebraMap _ _ p) = polyGm G p :=
  IsLocalization.lift_eq _ _

theorem ringPhi_incLm (a : RingB1 (k := k)) : ringPhim G (incL G a) = ringF1m G a := by
  simp [ringPhim, incL, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul]

theorem ringPhi_incRm (a : RingB2 G) : ringPhim G (incR G a) = ringF2m G a := by
  simp [ringPhim, incR, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul]

theorem polyG_X_zerom : polyGm G (X 0) = incL G (algebraMap (MvPolynomial (Fin 1) k) _ (X 0)) := by
  simp only [polyGm, aeval_X]; rfl

theorem polyG_X_succm (i : Fin n) :
    polyGm G (X i.succ) = incR G (algebraMap (MvPolynomial (Fin n) k) _ (X i)) := by
  simp only [polyGm, aeval_X]; exact Fin.cons_succ _ _ i

/-- **The ring isomorphism** `k[x_0,x_0⁻¹] ⊗_k k[x][1/G] ≃ k[x_0..x_n][1/(x_0² G)]`. -/
def ringEquivm : RingB1 (k := k) ⊗[k] RingB2 G ≃ₐ[k] RingAm G :=
  AlgEquiv.ofAlgHom (ringPhim G) (ringPsim G) (by
    apply Localization.algHom_ext (Submonoid.powers (X 0 * liftSucc G))
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · show ringPhim G (ringPsim G (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (X 0))) =
        algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (X 0)
      rw [ringPsi_algebraMapm, polyG_X_zerom, ringPhi_incLm, ringF1_algebraMapm]
      simp
    · show ringPhim G (ringPsim G (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (X i.succ))) =
        algebraMap (MvPolynomial (Fin (n + 1)) k) (RingAm G) (X i.succ)
      rw [ringPsi_algebraMapm, polyG_X_succm, ringPhi_incRm, ringF2_algebraMapm]
      simp)
    (by
    apply Algebra.TensorProduct.ext
    · apply Localization.algHom_ext (Submonoid.powers (X 0 : MvPolynomial (Fin 1) k))
      apply MvPolynomial.algHom_ext
      intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show ringPsim G (ringPhim G (incL G (algebraMap (MvPolynomial (Fin 1) k) _ (X 0)))) =
        incL G (algebraMap (MvPolynomial (Fin 1) k) _ (X 0))
      rw [ringPhi_incLm, ringF1_algebraMapm, ringPsi_algebraMapm]
      simpa using polyG_X_zerom G
    · apply Localization.algHom_ext (Submonoid.powers G)
      apply MvPolynomial.algHom_ext
      intro i
      show ringPsim G (ringPhim G (incR G (algebraMap (MvPolynomial (Fin n) k) _ (X i)))) =
        incR G (algebraMap (MvPolynomial (Fin n) k) _ (X i))
      rw [ringPhi_incRm, ringF2_algebraMapm, ringPsi_algebraMapm]
      rw [rename_X]
      exact polyG_X_succm G i)

end LocalModel
end ChowlaDraft
