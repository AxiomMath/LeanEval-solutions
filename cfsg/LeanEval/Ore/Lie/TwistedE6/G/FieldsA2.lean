module

public import LeanEval.Ore.Lie.TwistedE6.G.FieldsA

/-!
# ²E₆ `GaussCore` fields, part A2: radical normalisation (item FA)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
open MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

namespace A

open CFSG.LieType.SpecialLinear CFSG.LieType.Steinberg.Adjoint

theorem posExcept_iff (j) (β : Fin (Tag.rank .F4) → ℤ) :
    β ∈ (RootSystem.ofCartan (twistedDatum k θ).isFiniteType (twistedDatum k θ).divisible).posExcept
        (fnode j) ↔ (IsRoot .F4 β ∧ 0 < ht β ∧ β ≠ Pi.single (fnode j) 1) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨isRoot_of_mem_twistedDatum_roots θ h1, h2, fun h => h3 (Or.inl h)⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : β ∈ (twistedDatum k θ).roots := by rw [twistedDatum_roots]; exact h1
    refine ⟨⟨h1', h2⟩, ?_⟩
    rintro (h | h)
    · exact h3 h
    · have := eq_one_of_isRoot_nsmul (h ▸ h1 : IsRoot .F4 (2 • Pi.single (fnode j) 1))
      omega

theorem negExcept_iff (j) (β : Fin (Tag.rank .F4) → ℤ) :
    β ∈ (RootSystem.ofCartan (twistedDatum k θ).isFiniteType (twistedDatum k θ).divisible).negExcept
        (fnode j) ↔ (IsRoot .F4 β ∧ ht β < 0 ∧ β ≠ -Pi.single (fnode j) 1) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨isRoot_of_mem_twistedDatum_roots θ h1, h2, fun h => h3 (Or.inl h)⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : β ∈ (twistedDatum k θ).roots := by rw [twistedDatum_roots]; exact h1
    refine ⟨⟨h1', h2⟩, ?_⟩
    rintro (h | h)
    · exact h3 h
    · have := eq_one_of_isRoot_nsmul (isRoot_neg_iff.1 (h ▸ h1 : IsRoot .F4 (-(2 • Pi.single (fnode j) 1))))
      omega

theorem rad_eq (j) : Rad (θ := θ) j = posUnipotentExcept (twistedDatum k θ) (fnode j) := by
  refine le_antisymm (iSup₂_le fun β hβ => ?_) (iSup₂_le fun β hβ => ?_)
  · exact rootGroup_le_posUnipotentExcept ((posExcept_iff j β).2 hβ)
  · exact le_iSup₂_of_le (f := fun (β : Fin (Tag.rank .F4) → ℤ)
      (_ : β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ 0 < ht β ∧ β ≠ Pi.single (fnode j) 1}) =>
      twistedRootGroup k θ β) β ((posExcept_iff j β).1 hβ) le_rfl

theorem negrad_eq (j) : NegRad (θ := θ) j = negUnipotentExcept (twistedDatum k θ) (fnode j) := by
  refine le_antisymm (iSup₂_le fun β hβ => ?_) (iSup₂_le fun β hβ => ?_)
  · exact rootGroup_le_negUnipotentExcept ((negExcept_iff j β).2 hβ)
  · exact le_iSup₂_of_le (f := fun (β : Fin (Tag.rank .F4) → ℤ)
      (_ : β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ ht β < 0 ∧ β ≠ -Pi.single (fnode j) 1}) =>
      twistedRootGroup k θ β) β ((negExcept_iff j β).1 hβ) le_rfl

theorem slE_HSL (a : Fin (Tag.rank .E6)) (t : kˣ) : slE k a (HSL t) = e6Data_valid.hm k a t := by
  refine e6Data_valid.endo_injective k ?_
  change e6Data_valid.blockOp k a ((HSL t : Matrix.SpecialLinearGroup (Fin 2) k) :
    Matrix (Fin 2) (Fin 2) k) = e6Data_valid.endo k (e6Data_valid.hm k a t)
  rw [coe_HSL, e6Data_valid.blockOp_diag, e6Data_valid.endo_hm]

theorem map_HSL (t : (fixedFieldE6 θ)ˣ) :
    Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (HSL t) =
      HSL (Units.map (fixedFieldE6 θ).subtype.toMonoidHom t) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  fin_cases x <;> fin_cases y <;> simp [coe_HSL]

theorem tt_fix {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a) {i : Fin (Tag.rank .F4)}
    (hi : hHatE k θ i = (hFixE θ a).range) (t : (fixedFieldE6 θ)ˣ) :
    slFixedHom θ ha (HSL t) ∈ hHat k θ i := by
  rw [hHat, Subgroup.mem_subgroupOf, hi]
  refine ⟨⟨Units.map (fixedFieldE6 θ).subtype.toMonoidHom t,
    (mem_fixedUnits θ).2 t.val.2⟩, ?_⟩
  change e6Data_valid.hm k a _ = _
  rw [slFixedHom_val, map_HSL, slE_HSL]
  rfl

theorem tt_orb {a b : Fin (Tag.rank .E6)} (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5))
    {i : Fin (Tag.rank .F4)} (hi : hHatE k θ i = (hPairE θ a b).range) (t : kˣ) :
    slOrbitHom θ hθ hab (HSL t) ∈ hHat k θ i := by
  rw [hHat, Subgroup.mem_subgroupOf, hi]
  refine ⟨t, ?_⟩
  change e6Data_valid.hm k a t * e6Data_valid.hm k b (Units.map (θ : k →* k) t) =
    phiOrbit θ hab (slRankOne k a (HSL t))
  rw [phiOrbit_apply]
  change _ = (slE k a (HSL t)) * sigma k θ (slE k a (HSL t))
  rw [slE_HSL, sigma_hm, rhoPerm_of_orbit hab]

theorem tt_mem_hHat (j) (t : (Apar θ j)ˣ) : tt hθ j t ∈ hHat k θ (fnode j) := by
  match j, t with
  | ⟨0, _⟩, t => exact tt_orb hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) rfl t
  | ⟨1, _⟩, t => exact tt_orb hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) rfl t
  | ⟨2, _⟩, t => exact tt_fix (a := nd 3) (by decide) rfl t
  | ⟨3, _⟩, t => exact tt_fix (a := nd 1) (by decide) rfl t

end A

end CFSG.LeanEval.Ore.TwistedE6Core
