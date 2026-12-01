module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePFilt

/-!
# ²E₆(5), route P: `Pos = PosL · RadP 1` and `Neg = NegRadP 1 · NegL`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] {θ : k →+* k}

/-- weight-`0` positive roots: the positive part of the Levi -/
@[expose] def PosL (k : Type) [Field k] (θ : k →+* k) : Subgroup (fixedGroup k θ) :=
  ⨆ β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0 ∧ 0 < ht β}, twistedRootGroup k θ β

/-- weight-`0` negative roots -/
@[expose] def NegL (k : Type) [Field k] (θ : k →+* k) : Subgroup (fixedGroup k θ) :=
  ⨆ β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0 ∧ ht β < 0}, twistedRootGroup k θ β

/-- if `A` normalises `B` then every element of `A ⊔ B` is `a * b`. -/
theorem exists_mul_of_normalizer {G : Type*} [Group G] {A B : Subgroup G}
    (h : A ≤ Subgroup.normalizer (B : Set G)) :
    ∀ x ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  let S : Subgroup G :=
    { carrier := {x | ∃ a ∈ A, ∃ b ∈ B, x = a * b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        refine ⟨a * a', A.mul_mem ha ha', (a'⁻¹ * b * a') * b', ?_, ?_⟩
        · have := (Subgroup.mem_normalizer_iff.1 (h (A.inv_mem ha')) b).1 hb
          have h1 : a'⁻¹ * b * a' ∈ B := by simpa using this
          exact B.mul_mem h1 hb'
        · group
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, a * b⁻¹ * a⁻¹, ?_, by group⟩
        have := (Subgroup.mem_normalizer_iff.1 (h ha) b⁻¹).1 (B.inv_mem hb)
        simpa [mul_assoc] using this }
  have : A ⊔ B ≤ S := sup_le (fun a ha => ⟨a, ha, 1, B.one_mem, by simp⟩)
    (fun b hb => ⟨1, A.one_mem, b, hb, by simp⟩)
  exact fun x hx => this hx

/-- the reversed order `b * a`. -/
theorem exists_mul_of_normalizer' {G : Type*} [Group G] {A B : Subgroup G}
    (h : A ≤ Subgroup.normalizer (B : Set G)) :
    ∀ x ∈ A ⊔ B, ∃ b ∈ B, ∃ a ∈ A, x = b * a := by
  intro x hx
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mul_of_normalizer h x⁻¹
    ((A ⊔ B).inv_mem hx)
  refine ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, ?_⟩
  have := congrArg (fun z => z⁻¹) hab
  simpa using this

variable (hθ : ∀ c, θ (θ c) = c)

theorem PosL_le_LeviP : PosL k θ ≤ LeviP k θ hθ :=
  le_trans (iSup₂_le fun β hβ => le_iSup₂_of_le
    (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0}) => twistedRootGroup k θ β)
    β ⟨hβ.1, hβ.2.1⟩ le_rfl) le_sup_left

theorem NegL_le_LeviP : NegL k θ ≤ LeviP k θ hθ :=
  le_trans (iSup₂_le fun β hβ => le_iSup₂_of_le
    (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0}) => twistedRootGroup k θ β)
    β ⟨hβ.1, hβ.2.1⟩ le_rfl) le_sup_left

theorem LeviP_le_normalizer_RadP : LeviP k θ hθ ≤ Subgroup.normalizer (RadP k θ 1 : Set (fixedGroup k θ)) := by
  obtain ⟨⟨h, hF⟩, -⟩ := radFilt_e6t hθ
  have := h.norm 1 le_rfl
  rw [h.first] at this
  exact this

theorem LeviP_le_normalizer_NegRadP :
    LeviP k θ hθ ≤ Subgroup.normalizer (NegRadP k θ 1 : Set (fixedGroup k θ)) := by
  obtain ⟨-, ⟨h, hF⟩⟩ := radFilt_e6t hθ
  have := h.norm 1 le_rfl
  rw [h.first] at this
  exact this

include hθ in
theorem posDecomp_P :
    ∀ U ∈ posUnipotent (twistedDatum k θ), ∃ u ∈ PosL k θ, ∃ y ∈ RadP k θ 1, U = u * y := by
  have hle : posUnipotent (twistedDatum k θ) ≤ PosL k θ ⊔ RadP k θ 1 := by
    refine iSup₂_le fun β hβ => ?_
    have hroot := (mem_roots_iff k θ).1 hβ.1
    have hpos : 0 < ht β := hβ.2
    have hnn := (f4_ht_pos_iff β hroot).1 hpos (⟨1, by decide⟩ : Fin (Tag.rank .F4))
    by_cases h0 : wt1 β = 0
    · exact le_sup_of_le_left (le_iSup₂_of_le (f := fun β
        (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0 ∧ 0 < ht β}) =>
          twistedRootGroup k θ β) β ⟨hβ.1, h0, hpos⟩ le_rfl)
    · intro x hx
      refine Subgroup.mem_sup_right ?_
      exact Layer.mem_Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots wt1 hβ.1
        (by have : wt1 β = β (⟨1, by decide⟩ : Fin (Tag.rank .F4)) := rfl; omega) hx
  intro U hU
  exact exists_mul_of_normalizer ((PosL_le_LeviP hθ).trans (LeviP_le_normalizer_RadP hθ)) U (hle hU)

include hθ in
theorem negDecomp_P :
    ∀ V ∈ negUnipotent (twistedDatum k θ), ∃ x ∈ NegRadP k θ 1, ∃ v ∈ NegL k θ, V = x * v := by
  have hle : negUnipotent (twistedDatum k θ) ≤ NegL k θ ⊔ NegRadP k θ 1 := by
    refine iSup₂_le fun β hβ => ?_
    have hroot := (mem_roots_iff k θ).1 hβ.1
    have hneg : ht β < 0 := hβ.2
    have hnn := (f4_ht_neg_iff β hroot).1 hneg (⟨1, by decide⟩ : Fin (Tag.rank .F4))
    by_cases h0 : wt1 β = 0
    · exact le_sup_of_le_left (le_iSup₂_of_le (f := fun β
        (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0 ∧ ht β < 0}) =>
          twistedRootGroup k θ β) β ⟨hβ.1, h0, hneg⟩ le_rfl)
    · intro x hx
      refine Subgroup.mem_sup_right ?_
      exact Layer.mem_Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots (-wt1) hβ.1
        (by have : wt1 β = β (⟨1, by decide⟩ : Fin (Tag.rank .F4)) := rfl
            show 1 ≤ -(wt1 β)
            omega) hx
  intro V hV
  exact exists_mul_of_normalizer' ((NegL_le_LeviP hθ).trans (LeviP_le_normalizer_NegRadP hθ)) V (hle hV)

end CFSG.LeanEval.Ore.TwistedE6Core
