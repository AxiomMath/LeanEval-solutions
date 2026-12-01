module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.AffineInstances

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `k[x₀, x₀⁻¹] ⊗_k k[x][1/G] ≃ k[x₀,…,x_n][1/(x₀² G)]`

The ring-theoretic content of `U_{x₀² G} ≅ 𝔾_m ×_k U_G`.
-/

@[expose] public noncomputable section

universe u

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial TensorProduct

/-- `G ∈ k[x_1..x_n]` viewed in `k[x_0,x_1..x_n]` (not involving `x_0`). -/
noncomputable abbrev liftSucc {k : Type u} [Field k] {n : ℕ} (G : MvPolynomial (Fin n) k) :
    MvPolynomial (Fin (n + 1)) k :=
  MvPolynomial.rename Fin.succ G

variable {k : Type u} [Field k] {n : ℕ} (G : MvPolynomial (Fin n) k)

/-- The ring `k[x_0,…,x_n][1/(x_0² G)]`. -/
abbrev RingA := PrincipalOpenRing k (n + 1) (X 0 ^ 2 * liftSucc G)
/-- The ring `k[x_0][1/x_0]`. -/
abbrev RingB1 := PrincipalOpenRing k 1 (X 0 : MvPolynomial (Fin 1) k)
/-- The ring `k[x_1..x_n][1/G]`. -/
abbrev RingB2 := PrincipalOpenRing k n G

theorem isUnit_X0_RingA : IsUnit (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingA G) (X 0)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := RingA G) (X 0 ^ 2 * liftSucc G)
  rw [map_mul] at h
  have := isUnit_of_mul_isUnit_left h
  rw [map_pow] at this
  exact (isUnit_pow_iff two_ne_zero).1 this

theorem isUnit_liftSucc_RingA :
    IsUnit (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingA G) (liftSucc G)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := RingA G) (X 0 ^ 2 * liftSucc G)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem algebraMap_eq_aeval {σ : Type*} {B : Type*} [CommRing B] [Algebra k B] [Algebra (MvPolynomial σ k) B]
    [IsScalarTower k (MvPolynomial σ k) B]
    (p : MvPolynomial σ k) :
    algebraMap (MvPolynomial σ k) B p = aeval (fun i => algebraMap (MvPolynomial σ k) B (X i)) p := by
  have := MvPolynomial.aeval_unique (IsScalarTower.toAlgHom k (MvPolynomial σ k) B)
  exact congrArg (fun φ => φ p) this

/-- The map `k[x_0][1/x_0] → k[x_0..x_n][1/(x_0² G)]`. -/
def ringF1 : RingB1 (k := k) →ₐ[k] RingA G :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (X 0 : MvPolynomial (Fin 1) k))
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin (n + 1)) k) (RingA G)).comp
      (rename (fun _ => (0 : Fin (n + 1)))))
    (by
      rintro ⟨y, m, rfl⟩
      simpa using (isUnit_X0_RingA G).pow m)

/-- The map `k[x_1..x_n][1/G] → k[x_0..x_n][1/(x_0² G)]`. -/
def ringF2 : RingB2 G →ₐ[k] RingA G :=
  IsLocalization.liftAlgHom (M := Submonoid.powers G)
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin (n + 1)) k) (RingA G)).comp
      (rename Fin.succ))
    (by
      rintro ⟨y, m, rfl⟩
      simpa using (isUnit_liftSucc_RingA G).pow m)

theorem ringF1_algebraMap (p : MvPolynomial (Fin 1) k) :
    ringF1 G (algebraMap _ _ p) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (RingA G) (rename (fun _ => (0 : Fin (n + 1))) p) :=
  IsLocalization.lift_eq _ _

theorem ringF2_algebraMap (p : MvPolynomial (Fin n) k) :
    ringF2 G (algebraMap _ _ p) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) (RingA G) (rename Fin.succ p) :=
  IsLocalization.lift_eq _ _

/-- The forward map `k[x_0,x_0⁻¹] ⊗ k[x][1/G] → k[x_0..x_n][1/(x_0² G)]`. -/
def ringPhi : RingB1 (k := k) ⊗[k] RingB2 G →ₐ[k] RingA G :=
  Algebra.TensorProduct.lift (ringF1 G) (ringF2 G) (fun _ _ => Commute.all _ _)

/-- `a ↦ a ⊗ 1`. -/
abbrev incL : RingB1 (k := k) →ₐ[k] RingB1 (k := k) ⊗[k] RingB2 G :=
  Algebra.TensorProduct.includeLeft
/-- `b ↦ 1 ⊗ b`. -/
abbrev incR : RingB2 G →ₐ[k] RingB1 (k := k) ⊗[k] RingB2 G :=
  Algebra.TensorProduct.includeRight

/-- The polynomial map `k[x_0..x_n] → B1 ⊗ B2`. -/
def polyG : MvPolynomial (Fin (n + 1)) k →ₐ[k] RingB1 (k := k) ⊗[k] RingB2 G :=
  aeval (Fin.cons (α := fun _ => RingB1 (k := k) ⊗[k] RingB2 G)
    (incL G (algebraMap (MvPolynomial (Fin 1) k) _ (X 0)))
    (fun i : Fin n => incR G (algebraMap (MvPolynomial (Fin n) k) _ (X i))))

theorem polyG_liftSucc (p : MvPolynomial (Fin n) k) :
    polyG G (liftSucc p) = incR G (algebraMap _ (RingB2 G) p) := by
  rw [algebraMap_eq_aeval (B := RingB2 G) p, polyG, aeval_rename]
  have := MvPolynomial.comp_aeval (R := k) (S₁ := RingB2 G)
    (φ := incR G)
    (fun i => algebraMap (MvPolynomial (Fin n) k) (RingB2 G) (X i))
  rw [← AlgHom.comp_apply, this]
  exact congrArg (fun v => aeval v p) (funext fun i => Fin.cons_succ _ _ i)

theorem isUnit_polyG : ∀ y : Submonoid.powers (X 0 ^ 2 * liftSucc G),
    IsUnit (polyG G (y : MvPolynomial (Fin (n + 1)) k)) := by
  rintro ⟨y, m, rfl⟩
  have h1 : IsUnit (algebraMap (MvPolynomial (Fin 1) k) (RingB1 (k := k)) (X 0)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have h2 : IsUnit (algebraMap (MvPolynomial (Fin n) k) (RingB2 G) G) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_pow, map_mul, map_pow, polyG_liftSucc]
  refine IsUnit.pow _ (IsUnit.mul (IsUnit.pow _ ?_) ?_)
  · have : polyG G (X 0) = incL G (algebraMap (MvPolynomial (Fin 1) k) _ (X 0)) := by
      simp only [polyG, aeval_X]; rfl
    rw [this]
    exact h1.map (incL G)
  · exact h2.map _

/-- The inverse map. -/
def ringPsi : RingA G →ₐ[k] RingB1 (k := k) ⊗[k] RingB2 G :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (X 0 ^ 2 * liftSucc G)) (f := polyG G)
    (isUnit_polyG G)

theorem ringPsi_algebraMap (p : MvPolynomial (Fin (n + 1)) k) :
    ringPsi G (algebraMap _ _ p) = polyG G p :=
  IsLocalization.lift_eq _ _

theorem ringPhi_incL (a : RingB1 (k := k)) : ringPhi G (incL G a) = ringF1 G a := by
  simp [ringPhi, incL, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul]

theorem ringPhi_incR (a : RingB2 G) : ringPhi G (incR G a) = ringF2 G a := by
  simp [ringPhi, incR, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul]

theorem polyG_X_zero : polyG G (X 0) = incL G (algebraMap (MvPolynomial (Fin 1) k) _ (X 0)) := by
  simp only [polyG, aeval_X]; rfl

theorem polyG_X_succ (i : Fin n) :
    polyG G (X i.succ) = incR G (algebraMap (MvPolynomial (Fin n) k) _ (X i)) := by
  simp only [polyG, aeval_X]; exact Fin.cons_succ _ _ i

/-- **The ring isomorphism** `k[x_0,x_0⁻¹] ⊗_k k[x][1/G] ≃ k[x_0..x_n][1/(x_0² G)]`. -/
def ringEquiv : RingB1 (k := k) ⊗[k] RingB2 G ≃ₐ[k] RingA G :=
  AlgEquiv.ofAlgHom (ringPhi G) (ringPsi G) (by
    apply Localization.algHom_ext (Submonoid.powers (X 0 ^ 2 * liftSucc G))
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · show ringPhi G (ringPsi G (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingA G) (X 0))) =
        algebraMap (MvPolynomial (Fin (n + 1)) k) (RingA G) (X 0)
      rw [ringPsi_algebraMap, polyG_X_zero, ringPhi_incL, ringF1_algebraMap]
      simp
    · show ringPhi G (ringPsi G (algebraMap (MvPolynomial (Fin (n + 1)) k) (RingA G) (X i.succ))) =
        algebraMap (MvPolynomial (Fin (n + 1)) k) (RingA G) (X i.succ)
      rw [ringPsi_algebraMap, polyG_X_succ, ringPhi_incR, ringF2_algebraMap]
      simp)
    (by
    apply Algebra.TensorProduct.ext
    · apply Localization.algHom_ext (Submonoid.powers (X 0 : MvPolynomial (Fin 1) k))
      apply MvPolynomial.algHom_ext
      intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show ringPsi G (ringPhi G (incL G (algebraMap (MvPolynomial (Fin 1) k) _ (X 0)))) =
        incL G (algebraMap (MvPolynomial (Fin 1) k) _ (X 0))
      rw [ringPhi_incL, ringF1_algebraMap, ringPsi_algebraMap]
      simpa using polyG_X_zero G
    · apply Localization.algHom_ext (Submonoid.powers G)
      apply MvPolynomial.algHom_ext
      intro i
      show ringPsi G (ringPhi G (incR G (algebraMap (MvPolynomial (Fin n) k) _ (X i)))) =
        incR G (algebraMap (MvPolynomial (Fin n) k) _ (X i))
      rw [ringPhi_incR, ringF2_algebraMap, ringPsi_algebraMap]
      rw [rename_X]
      exact polyG_X_succ G i)

end LocalModel
end ChowlaDraft
