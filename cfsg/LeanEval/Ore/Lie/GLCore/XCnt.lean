module

public import LeanEval.Ore.Lie.GLCore.XAux
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# GLCore: counting lemmas for kernels of linear maps

Dimension and cardinality bounds for kernels (`finrank_ker_add_le`, `card_ker_le`, `card_bad_le`) and the existence of a vector outside a union of few subspaces (`exists_not_bad`).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- rank-one embedding -/
@[expose] def rankOne {d : ℕ} (w : Fin d → K) : (Fin d → K) →ₗ[K] Matrix (Fin d) (Fin d) K where
  toFun ℓ := vecMulVec w ℓ
  map_add' a b := by ext i j; simp [vecMulVec, mul_add]
  map_smul' c a := by ext i j; simp [vecMulVec, mul_left_comm]

theorem finrank_ker_add_le {d : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (T : Matrix (Fin d) (Fin d) K →ₗ[K] M) (w : Fin d → K)
    (hinj : Function.Injective fun ℓ : Fin d → K => T (vecMulVec w ℓ)) :
    Module.finrank K (LinearMap.ker T) + d ≤ d * d := by
  have h1 : Function.Injective (T ∘ₗ rankOne w) := hinj
  have h2 : Module.finrank K (LinearMap.range (T ∘ₗ rankOne w)) = d := by
    rw [LinearMap.finrank_range_of_inj h1]; simp
  have h3 : Module.finrank K (LinearMap.range (T ∘ₗ rankOne w)) ≤ Module.finrank K (LinearMap.range T) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have h4 := LinearMap.finrank_range_add_finrank_ker T
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h4
  omega

theorem card_ker_le [Fintype K] {d : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (T : Matrix (Fin d) (Fin d) K →ₗ[K] M) (w : Fin d → K)
    (hinj : Function.Injective fun ℓ : Fin d → K => T (vecMulVec w ℓ)) :
    Nat.card (LinearMap.ker T) ≤ Fintype.card K ^ (d * d - d) := by
  have := finrank_ker_add_le T w hinj
  classical
  haveI : Fintype (LinearMap.ker T) := Fintype.ofFinite _
  have e : Fintype.card (LinearMap.ker T) = Fintype.card K ^ Module.finrank K (LinearMap.ker T) :=
    Module.card_eq_pow_finrank
  rw [Nat.card_eq_fintype_card, e]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

open scoped Classical in
theorem card_bad_le [Fintype K] {d : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (T : Matrix (Fin d) (Fin d) K →ₗ[K] M) (w : Fin d → K)
    (hinj : Function.Injective fun ℓ : Fin d → K => T (vecMulVec w ℓ))
    (e : GL (Fin d) K → Matrix (Fin d) (Fin d) K) (he : Function.Injective e) (hne : ∀ g, e g ≠ 0) :
    (Finset.univ.filter fun g : GL (Fin d) K => T (e g) = 0).card ≤ Fintype.card K ^ (d * d - d) - 1 := by
  have hk := card_ker_le T w hinj
  have hcard : Nat.card (LinearMap.ker T) = (Finset.univ.filter fun k : Matrix (Fin d) (Fin d) K => T k = 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [LinearMap.mem_ker]
  have h0 : (0 : Matrix (Fin d) (Fin d) K) ∈ Finset.univ.filter fun k : Matrix (Fin d) (Fin d) K => T k = 0 := by
    simp
  have hsub : (Finset.univ.filter fun g : GL (Fin d) K => T (e g) = 0).image e ⊆
      (Finset.univ.filter fun k : Matrix (Fin d) (Fin d) K => T k = 0).erase 0 := by
    intro k hk'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp [hg, hne g]
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ he, Finset.card_erase_of_mem h0] at this
  omega

open scoped Classical in
theorem exists_not_bad [Fintype K] {d : ℕ} {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂]
    (T₁ : Matrix (Fin d) (Fin d) K →ₗ[K] M₁) (w₁ : Fin d → K)
    (hinj₁ : Function.Injective fun ℓ : Fin d → K => T₁ (vecMulVec w₁ ℓ))
    (e₁ : GL (Fin d) K → Matrix (Fin d) (Fin d) K) (he₁ : Function.Injective e₁) (hne₁ : ∀ g, e₁ g ≠ 0)
    (T₂ : Matrix (Fin d) (Fin d) K →ₗ[K] M₂) (w₂ : Fin d → K)
    (hinj₂ : Function.Injective fun ℓ : Fin d → K => T₂ (vecMulVec w₂ ℓ))
    (e₂ : GL (Fin d) K → Matrix (Fin d) (Fin d) K) (he₂ : Function.Injective e₂) (hne₂ : ∀ g, e₂ g ≠ 0)
    (hcnt : 2 * (Fintype.card K ^ (d * d - d) - 1) < Nat.card (GL (Fin d) K)) :
    ∃ g : GL (Fin d) K, T₁ (e₁ g) ≠ 0 ∧ T₂ (e₂ g) ≠ 0 := by
  have c1 := card_bad_le T₁ w₁ hinj₁ e₁ he₁ hne₁
  have c2 := card_bad_le T₂ w₂ hinj₂ e₂ he₂ hne₂
  by_contra hcon
  push_neg at hcon
  have hsub : (Finset.univ : Finset (GL (Fin d) K)) ⊆
      (Finset.univ.filter fun g : GL (Fin d) K => T₁ (e₁ g) = 0) ∪
      (Finset.univ.filter fun g : GL (Fin d) K => T₂ (e₂ g) = 0) := by
    intro g _
    by_cases h1 : T₁ (e₁ g) = 0
    · simp [h1]
    · simp [hcon g h1]
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h3
  omega

end CFSG.LeanEval.Ore.GLCore
