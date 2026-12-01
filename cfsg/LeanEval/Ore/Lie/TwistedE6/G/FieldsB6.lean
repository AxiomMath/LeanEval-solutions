module

public import LeanEval.Ore.Lie.TwistedE6.G.FieldsB5

/-!
# ²E₆ `GaussCore` fields, part B6: `neg_decomp`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
  CFSG.LieType.SpecialLinear CFSG.LieType.Steinberg.Adjoint
open MinData.Valid
open scoped commutatorElement

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

namespace B

theorem neg_single_nonpos {n : ℕ} (j : Fin n) : (-Pi.single j 1 : Fin n → ℤ) ≤ 0 := by
  intro i
  rw [Pi.neg_apply]
  rcases eq_or_ne i j with rfl | h
  · simp
  · rw [Pi.single_eq_of_ne h]; simp

theorem two_smul_not_root (j : Fin (Tag.rank .F4)) :
    ¬ IsRoot .F4 (2 • (Pi.single j 1 : Fin (Tag.rank .F4) → ℤ)) := fun h =>
  absurd (eq_one_of_isRoot_nsmul h) (by norm_num)

theorem negUnipotent_eq_sup (j : Fin (twistedDatum k θ).rank) :
    negUnipotent (twistedDatum k θ) =
      negUnipotentExcept (twistedDatum k θ) j ⊔ (twistedDatum k θ).rootGroup (-Pi.single j 1) := by
  set Φ := RootSystem.ofCartan (twistedDatum k θ).isFiniteType (twistedDatum k θ).divisible with hΦ
  have hneg : (-Pi.single j 1 : Fin (twistedDatum k θ).rank → ℤ) ∈ (twistedDatum k θ).roots :=
    Φ.neg_mem _ (Φ.single_mem j)
  apply le_antisymm
  · refine iSup₂_le fun γ hγ => ?_
    by_cases h1 : γ = -Pi.single j 1
    · subst h1
      exact le_sup_right
    by_cases h2 : γ = -(2 • Pi.single j 1)
    · exfalso
      have hr : IsRoot .F4 γ := by
        have := hγ.1
        rwa [twistedDatum_roots] at this
      refine two_smul_not_root j ?_
      have e : (-γ : Fin (Tag.rank .F4) → ℤ) = 2 • Pi.single j 1 := by
        rw [h2]; funext i; simp
      exact e ▸ IsRoot.neg hr
    · refine le_sup_of_le_left (le_iSup₂_of_le (f := fun γ (_ : γ ∈ Φ.negExcept j) =>
        (twistedDatum k θ).rootGroup γ) γ ⟨hγ, ?_⟩ le_rfl)
      rintro (h | h)
      · exact h1 h
      · exact h2 h
  · refine sup_le (iSup₂_le fun γ hγ => ?_) ?_
    · exact le_iSup₂_of_le (f := fun γ (_ : γ ∈ {γ | γ ∈ (twistedDatum k θ).roots ∧ ht γ < 0}) =>
        (twistedDatum k θ).rootGroup γ) γ hγ.1 le_rfl
    · refine le_iSup₂_of_le (f := fun γ (_ : γ ∈ {γ | γ ∈ (twistedDatum k θ).roots ∧ ht γ < 0}) =>
        (twistedDatum k θ).rootGroup γ) (-Pi.single j 1) ⟨hneg, ?_⟩ le_rfl
      exact ht_neg_of_nonpos (D := twistedDatum k θ) hneg (neg_single_nonpos j)

theorem neg_decomp (j) {V : fixedGroup k θ} (hV : V ∈ Neg (θ := θ)) :
    ∃ c : Apar θ j, ∃ n ∈ NegRad j, V = yy hθ j c * n := by
  have hext := twistedDatum_steinbergExtras θ hθ
  have h : V⁻¹ ∈ (negUnipotent (twistedDatum k θ) : Subgroup (fixedGroup k θ)) := inv_mem hV
  rw [negUnipotent_eq_sup (fnode j), ← SetLike.mem_coe,
    Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (rootGroup_neg_single_le_normalizer_negExcept hext (fnode j)), Set.mem_mul] at h
  obtain ⟨q, hq, x, hx, hqx⟩ := h
  obtain ⟨c, rfl⟩ := root_neg_single_eq hθ j hx
  refine ⟨-c, q⁻¹, by rw [A.negrad_eq]; exact inv_mem hq, ?_⟩
  have h1 : yy hθ j (-c) = (yy hθ j c)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← yy_add, neg_add_cancel, yy_zero]
  rw [h1, ← mul_inv_rev, hqx, inv_inv]

end B

end CFSG.LeanEval.Ore.TwistedE6Core
