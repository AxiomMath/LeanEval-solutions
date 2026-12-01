module

public import LeanEval.Ore.Lie.TwistedE6.G.Fields

/-!
# ²E₆: helper facts for the Gauss step (torus in the Borel, `yy` surjects onto `X_{-α}`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
  MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem slE_HSL (a : Fin (Tag.rank .E6)) (t : kˣ) :
    (slE k a (HSL t) : e6Data_valid.minGroup k) = e6Data_valid.hm k a t := by
  apply e6Data_valid.endo_injective k
  rw [e6Data_valid.endo_hm]
  exact e6Data_valid.blockOp_diag k a t

theorem slOrbit_HSL {a b : Fin (Tag.rank .E6)}
    (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5)) (t : kˣ) :
    (slOrbitHom θ hθ hab (HSL t) : e6Data_valid.minGroup k) =
      e6Data_valid.hm k a t * e6Data_valid.hm k b (Units.map (θ : k →* k) t) := by
  change phiOrbit θ hab (slRankOne k a (HSL t)) = _
  rw [phiOrbit_apply]
  have h1 : (slRankOne k a (HSL t) : e6Data_valid.minGroup k) = e6Data_valid.hm k a t :=
    slE_HSL a t
  rw [h1, sigma_hm, rhoPerm_of_orbit hab]

theorem map_subtype_HSL (t : (fixedFieldE6 θ)ˣ) :
    Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (HSL t) =
      HSL (Units.map (fixedFieldE6 θ).subtype.toMonoidHom t) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases x <;> fin_cases y <;> simp [coe_HSL, RingHom.mapMatrix_apply]

theorem slFixed_HSL {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a) (t : (fixedFieldE6 θ)ˣ) :
    (slFixedHom θ ha (HSL t) : e6Data_valid.minGroup k) =
      e6Data_valid.hm k a (Units.map (fixedFieldE6 θ).subtype.toMonoidHom t) := by
  rw [slFixedHom_val, map_subtype_HSL]
  exact slE_HSL a _

theorem slFixed_HSL_mem {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a) (t : (fixedFieldE6 θ)ˣ) :
    (slFixedHom θ ha (HSL t) : e6Data_valid.minGroup k) ∈ (hFixE θ a).range := by
  rw [slFixed_HSL]
  refine ⟨⟨Units.map (fixedFieldE6 θ).subtype.toMonoidHom t, ?_⟩, rfl⟩
  rw [mem_fixedUnits]
  simp only [Units.coe_map, MonoidHom.coe_coe]
  exact t.1.2

theorem tt_mem_hHat (j : Fin (Tag.rank .F4)) (t : (Apar θ j)ˣ) :
    tt hθ j t ∈ hHat k θ (fnode j) := by
  rw [hHat, Subgroup.mem_subgroupOf]
  match j, t with
  | ⟨0, _⟩, t =>
    exact ⟨t, (slOrbit_HSL hθ (Or.inr ⟨rfl, rfl⟩) t).symm⟩
  | ⟨1, _⟩, t =>
    exact ⟨t, (slOrbit_HSL hθ (Or.inl ⟨rfl, rfl⟩) t).symm⟩
  | ⟨2, _⟩, t => exact slFixed_HSL_mem (a := nd 3) (by decide) t
  | ⟨3, _⟩, t => exact slFixed_HSL_mem (a := nd 1) (by decide) t

theorem tor_le_hHat : Tor hθ ≤ ⨆ i, hHat k θ i :=
  iSup_le fun j => (Subgroup.closure_le _).2 (by
    rintro _ ⟨t, rfl⟩
    exact Subgroup.mem_iSup_of_mem (fnode j) (tt_mem_hHat hθ j t))

end CFSG.LeanEval.Ore.TwistedE6Core
