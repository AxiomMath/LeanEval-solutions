module

public import LeanEval.Ore.Lie.TwistedE6.G.FieldsB4

/-!
# ²E₆ `GaussCore` fields, part B5: `pos_decomp`, `neg_decomp`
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

theorem orb_single {a b : Fin (Tag.rank .E6)} (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5))
    {i : Fin (Tag.rank .F4)} (hi : orbitMap a = i) {u : fixedGroup k θ}
    (hu : u ∈ twistedRootGroup k θ (Pi.single i 1)) : ∃ c : k, u = slOrbitHom θ hθ hab (uSL c) := by
  subst hi
  have hρ := rhoPerm_of_orbit hab
  have hne : TwistedE6.rho (Pi.single a 1) ≠ Pi.single a 1 := by
    rw [TwistedE6.rho_single, hρ]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [← proj_single] at hu
  obtain ⟨c, hc⟩ := (mem_twistedRootGroup_iff_of_pair θ (isRoot_single _ a) rfl hne u).1 hu
  refine ⟨c, Subtype.ext ?_⟩
  rw [hc, show uSL c = slUpper k c from rfl, slOrbitHom_upper, TwistedE6.rho_single, hρ,
    twistSign_single, Int.cast_one, one_mul]

theorem orb_neg_single {a b : Fin (Tag.rank .E6)}
    (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5))
    {i : Fin (Tag.rank .F4)} (hi : orbitMap a = i) {u : fixedGroup k θ}
    (hu : u ∈ twistedRootGroup k θ (-Pi.single i 1)) : ∃ c : k, u = slOrbitHom θ hθ hab (vSL c) := by
  subst hi
  have hρ := rhoPerm_of_orbit hab
  have hne : TwistedE6.rho (-Pi.single a 1) ≠ -Pi.single a 1 := by
    rw [TwistedE6.rho_neg_single, hρ]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [← proj_neg_single] at hu
  obtain ⟨c, hc⟩ := (mem_twistedRootGroup_iff_of_pair θ (isRoot_neg_single _ a) rfl hne u).1 hu
  refine ⟨c, Subtype.ext ?_⟩
  rw [hc, show vSL c = slLower k c from rfl, slOrbitHom_lower, TwistedE6.rho_neg_single, hρ,
    twistSign_neg_single, Int.cast_one, one_mul]

theorem fix_single {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a)
    {i : Fin (Tag.rank .F4)} (hi : orbitMap a = i) {u : fixedGroup k θ}
    (hu : u ∈ twistedRootGroup k θ (Pi.single i 1)) :
    ∃ c : fixedFieldE6 θ, u = slFixedHom θ ha (uSL c) := by
  subst hi
  have h1 : TwistedE6.rho (Pi.single a 1) = Pi.single a 1 := by rw [TwistedE6.rho_single, ha]
  rw [← proj_single] at hu
  obtain ⟨c, hc, huc⟩ := (mem_twistedRootGroup_iff_of_fixed θ (isRoot_single _ a) rfl h1 u).1 hu
  refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
  rw [huc, slFixedHom_val, A.map_uSL, slE_upper]

theorem fix_neg_single {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a)
    {i : Fin (Tag.rank .F4)} (hi : orbitMap a = i) {u : fixedGroup k θ}
    (hu : u ∈ twistedRootGroup k θ (-Pi.single i 1)) :
    ∃ c : fixedFieldE6 θ, u = slFixedHom θ ha (vSL c) := by
  subst hi
  have h1 : TwistedE6.rho (-Pi.single a 1) = -Pi.single a 1 := by rw [TwistedE6.rho_neg_single, ha]
  rw [← proj_neg_single] at hu
  obtain ⟨c, hc, huc⟩ :=
    (mem_twistedRootGroup_iff_of_fixed θ (isRoot_neg_single _ a) rfl h1 u).1 hu
  refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
  rw [huc, slFixedHom_val, A.map_vSL, slE_lower]

theorem root_single_eq (j) {u : fixedGroup k θ}
    (hu : u ∈ twistedRootGroup k θ (Pi.single (fnode j) 1)) : ∃ b : Apar θ j, u = xx hθ j b := by
  match j with
  | ⟨0, _⟩ => exact orb_single hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) (i := ⟨3, by decide⟩) (by decide) hu
  | ⟨1, _⟩ => exact orb_single hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) (i := ⟨2, by decide⟩) (by decide) hu
  | ⟨2, _⟩ => exact fix_single (a := nd 3) (by decide) (i := ⟨1, by decide⟩) (by decide) hu
  | ⟨3, _⟩ => exact fix_single (a := nd 1) (by decide) (i := ⟨0, by decide⟩) (by decide) hu

theorem root_neg_single_eq (j) {u : fixedGroup k θ}
    (hu : u ∈ twistedRootGroup k θ (-Pi.single (fnode j) 1)) : ∃ b : Apar θ j, u = yy hθ j b := by
  match j with
  | ⟨0, _⟩ => exact orb_neg_single hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) (i := ⟨3, by decide⟩) (by decide) hu
  | ⟨1, _⟩ => exact orb_neg_single hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) (i := ⟨2, by decide⟩) (by decide) hu
  | ⟨2, _⟩ => exact fix_neg_single (a := nd 3) (by decide) (i := ⟨1, by decide⟩) (by decide) hu
  | ⟨3, _⟩ => exact fix_neg_single (a := nd 1) (by decide) (i := ⟨0, by decide⟩) (by decide) hu

theorem pos_decomp (j) {U : fixedGroup k θ} (hU : U ∈ Pos (θ := θ)) :
    ∃ q ∈ Rad j, ∃ b : Apar θ j, U = q * xx hθ j b := by
  have hext := twistedDatum_steinbergExtras θ hθ
  have h : U ∈ (posUnipotent (twistedDatum k θ) : Subgroup (fixedGroup k θ)) := hU
  rw [posUnipotent_eq_sup hext (fnode j), ← SetLike.mem_coe,
    Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (rootGroup_single_le_normalizer hext (fnode j)), Set.mem_mul] at h
  obtain ⟨q, hq, x, hx, rfl⟩ := h
  obtain ⟨b, rfl⟩ := root_single_eq hθ j hx
  exact ⟨q, by rw [A.rad_eq]; exact hq, b, rfl⟩

end B

end CFSG.LeanEval.Ore.TwistedE6Core
