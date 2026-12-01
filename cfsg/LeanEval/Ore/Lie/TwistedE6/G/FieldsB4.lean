module

public import LeanEval.Ore.Lie.TwistedE6.G.FieldsB3

/-!
# ²E₆ `GaussCore` fields, part B4: `tor_conj` for the four rank-one groups
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
  CFSG.ClassicalInvolution.Q3
open MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

namespace B

theorem tor_conj_orb {a b : Fin (Tag.rank .E6)}
    (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5)) {T : fixedGroup k θ} (hT : T ∈ Tor hθ) :
    (∃ ε : kˣ, ∀ c : k, T * slOrbitHom θ hθ hab (uSL c) * T⁻¹ =
        slOrbitHom θ hθ hab (uSL ((ε : k) * c))) ∧
    (∃ ε : kˣ, ∀ c : k, T * slOrbitHom θ hθ hab (vSL c) * T⁻¹ =
        slOrbitHom θ hθ hab (vSL ((ε : k) * c))) := by
  obtain ⟨u, hu⟩ := tor_form hθ hT
  have hρ := rhoPerm_of_orbit hab
  have hne : Pi.single b 1 ≠ (Pi.single a 1 : Fin (Tag.rank .E6) → ℤ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hne' : -Pi.single b 1 ≠ (-Pi.single a 1 : Fin (Tag.rank .E6) → ℤ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨?_, ?_⟩
  · obtain ⟨ε, hε⟩ := pair_conj hθ (isRoot_single _ a)
      (by rw [TwistedE6.rho_single, hρ]) hne (by rw [twistSign_single]) hT hu
    refine ⟨ε, fun c => Subtype.ext ?_⟩
    change (T : e6Data_valid.minGroup k) * (slOrbitHom θ hθ hab (slUpper k c) :
      e6Data_valid.minGroup k) * (T : e6Data_valid.minGroup k)⁻¹ =
      (slOrbitHom θ hθ hab (slUpper k ((ε : k) * c)) : e6Data_valid.minGroup k)
    rw [slOrbitHom_upper, slOrbitHom_upper]
    exact hε c
  · obtain ⟨ε, hε⟩ := pair_conj hθ (isRoot_neg_single _ a)
      (by rw [TwistedE6.rho_neg_single, hρ]) hne' (by rw [twistSign_neg_single]) hT hu
    refine ⟨ε, fun c => Subtype.ext ?_⟩
    change (T : e6Data_valid.minGroup k) * (slOrbitHom θ hθ hab (slLower k c) :
      e6Data_valid.minGroup k) * (T : e6Data_valid.minGroup k)⁻¹ =
      (slOrbitHom θ hθ hab (slLower k ((ε : k) * c)) : e6Data_valid.minGroup k)
    rw [slOrbitHom_lower, slOrbitHom_lower]
    exact hε c

theorem tor_conj_fix {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a) {T : fixedGroup k θ}
    (hT : T ∈ Tor hθ) :
    (∃ ε : (fixedFieldE6 θ)ˣ, ∀ c : fixedFieldE6 θ, T * slFixedHom θ ha (uSL c) * T⁻¹ =
        slFixedHom θ ha (uSL ((ε : fixedFieldE6 θ) * c))) ∧
    (∃ ε : (fixedFieldE6 θ)ˣ, ∀ c : fixedFieldE6 θ, T * slFixedHom θ ha (vSL c) * T⁻¹ =
        slFixedHom θ ha (vSL ((ε : fixedFieldE6 θ) * c))) := by
  obtain ⟨u, hu⟩ := tor_form hθ hT
  refine ⟨?_, ?_⟩
  · obtain ⟨ε, hε⟩ := fix_conj hθ (isRoot_single _ a) (by rw [TwistedE6.rho_single, ha]) hT hu
    refine ⟨ε, fun c => Subtype.ext ?_⟩
    change (T : e6Data_valid.minGroup k) * (slFixedHom θ ha (uSL c) :
      e6Data_valid.minGroup k) * (T : e6Data_valid.minGroup k)⁻¹ =
      (slFixedHom θ ha (uSL ((ε : fixedFieldE6 θ) * c)) : e6Data_valid.minGroup k)
    rw [slFixedHom_val, slFixedHom_val, A.map_uSL, A.map_uSL, slE_upper, slE_upper]
    exact hε c
  · obtain ⟨ε, hε⟩ := fix_conj hθ (isRoot_neg_single _ a) (by rw [TwistedE6.rho_neg_single, ha]) hT hu
    refine ⟨ε, fun c => Subtype.ext ?_⟩
    change (T : e6Data_valid.minGroup k) * (slFixedHom θ ha (vSL c) :
      e6Data_valid.minGroup k) * (T : e6Data_valid.minGroup k)⁻¹ =
      (slFixedHom θ ha (vSL ((ε : fixedFieldE6 θ) * c)) : e6Data_valid.minGroup k)
    rw [slFixedHom_val, slFixedHom_val, A.map_vSL, A.map_vSL, slE_lower, slE_lower]
    exact hε c

theorem tor_conj (j) {T : fixedGroup k θ} (hT : T ∈ Tor hθ) :
    (∃ ε : (Apar θ j)ˣ, ∀ c, T * xx hθ j c * T⁻¹ = xx hθ j ((ε : Apar θ j) * c)) ∧
    (∃ ε : (Apar θ j)ˣ, ∀ c, T * yy hθ j c * T⁻¹ = yy hθ j ((ε : Apar θ j) * c)) := by
  match j with
  | ⟨0, _⟩ => exact tor_conj_orb hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) hT
  | ⟨1, _⟩ => exact tor_conj_orb hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) hT
  | ⟨2, _⟩ => exact tor_conj_fix hθ (a := nd 3) (by decide) hT
  | ⟨3, _⟩ => exact tor_conj_fix hθ (a := nd 1) (by decide) hT

end B

end CFSG.LeanEval.Ore.TwistedE6Core
