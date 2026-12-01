module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDTrace

set_option maxSynthPendingDepth 3

/-!
# `k₁[X]_f ≅ k₁ ⊗_k k[X]_f`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] (f : k[X]) (k₁ : Type u) [Field k₁] [Algebra k k₁]

theorem tensor_compat :
    (algebraMap k₁ (k₁ ⊗[k] Localization.Away f)).comp (algebraMap k k₁) =
      (inclA f k₁).comp (algebraMap k (Localization.Away f)) := by
  ext x
  simp [inclA, Algebra.TensorProduct.algebraMap_apply]

/-- `A₁ → k₁ ⊗_k A`. -/
def ρ1 : A1 f k₁ →+* k₁ ⊗[k] Localization.Away f :=
  lift1 f k₁ (algebraMap k₁ _) (inclA f k₁) (tensor_compat f k₁)

theorem ιk_algebraMap (c : k) : ιk f k₁ (algebraMap k k₁ c) = algebraMap k (A1 f k₁) c := by
  simp only [ιk, RingHom.coe_comp, Function.comp_apply]
  rw [← Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply k k₁[X] (A1 f k₁) c]

theorem ιA_algebraMap_k (c : k) :
    ιA f k₁ (algebraMap k (Localization.Away f) c) = algebraMap k (A1 f k₁) c := by
  rw [IsScalarTower.algebraMap_apply k k[X] (Localization.Away f) c, ιA_algebraMap,
    Polynomial.algebraMap_eq, Polynomial.map_C]
  rw [← Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply k k₁[X] (A1 f k₁) c]

/-- the `k`-algebra map `k₁ → A₁`. -/
def ιkAlg : k₁ →ₐ[k] A1 f k₁ := { ιk f k₁ with commutes' := ιk_algebraMap f k₁ }

/-- the `k`-algebra map `A → A₁`. -/
def ιAAlg : Localization.Away f →ₐ[k] A1 f k₁ := { ιA f k₁ with commutes' := ιA_algebraMap_k f k₁ }

/-- `k₁ ⊗_k A → A₁`. -/
def σ1 : k₁ ⊗[k] Localization.Away f →+* A1 f k₁ :=
  (Algebra.TensorProduct.lift (ιkAlg f k₁) (ιAAlg f k₁) (fun _ _ => Commute.all _ _)).toRingHom

theorem σ1_ρ1 : (σ1 f k₁).comp (ρ1 f k₁) = RingHom.id _ := by
  apply A1_ringHom_ext
  · rw [RingHom.comp_assoc, ρ1, lift1_comp_ιk]
    ext c
    simp [σ1, ιkAlg]
  · rw [RingHom.comp_assoc, ρ1, lift1_comp_ιA]
    ext c
    simp [σ1, ιAAlg, inclA]

theorem ρ1_comp_ιA : (ρ1 f k₁).comp (ιA f k₁) = inclA f k₁ := lift1_comp_ιA _ _ _ _ _

theorem ρ1_comp_ιk : (ρ1 f k₁).comp (ιk f k₁) = algebraMap k₁ (k₁ ⊗[k] Localization.Away f) :=
  lift1_comp_ιk _ _ _ _ _

theorem ρ1_σ1 : (ρ1 f k₁).comp (σ1 f k₁) = RingHom.id _ := by
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h1 : σ1 f k₁ (a ⊗ₜ[k] b) = ιk f k₁ a * ιA f k₁ b := by
      simp [σ1, ιkAlg, ιAAlg]
    have h2 : ρ1 f k₁ (ιk f k₁ a) = algebraMap k₁ _ a := congrArg (fun φ => φ a) (ρ1_comp_ιk f k₁)
    have h3 : ρ1 f k₁ (ιA f k₁ b) = inclA f k₁ b := congrArg (fun φ => φ b) (ρ1_comp_ιA f k₁)
    simp only [RingHom.comp_apply, RingHom.id_apply, h1, map_mul, h2, h3]
    simp [inclA, Algebra.TensorProduct.algebraMap_apply]
  | add x y hx hy => simp only [map_add, RingHom.comp_apply] at *; rw [hx, hy]

theorem σ1_comp_inclA : (σ1 f k₁).comp (inclA f k₁) = ιA f k₁ := by
  ext c
  simp [σ1, ιAAlg, inclA]

/-- the localization map `k[X]_f → k[X]_{f g}`. -/
def resMap (g : k[X]) : Localization.Away f →+* Localization.Away (f * g) :=
  IsLocalization.Away.lift f (g := algebraMap k[X] (Localization.Away (f * g))) (by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f * g)) (f * g)
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_left h)

end KLOS.Descent
end
