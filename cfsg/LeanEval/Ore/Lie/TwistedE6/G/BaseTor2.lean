module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseTor1
public import LeanEval.Ore.Lie.TwistedE6.G.Helpers
public import LeanEval.Ore.Lie.TwistedE6.G.Inst

/-!
# ²E₆ base case (I3-base), torus layer 2: `T ∈ Tor` commuting with all `xx j` is central
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem map_subtype_uSL_bt (c : fixedFieldE6 θ) :
    Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (uSL c) = slUpper k (c : k) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases x <;> fin_cases y <;> simp [coe_uSL, slUpper, RingHom.mapMatrix_apply]

theorem xx_val_pair0 (x : k) :
    ((xx hθ (⟨0, by decide⟩ : Fin (Tag.rank .F4)) x : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single (nd 0) 1) x * e6Data_valid.xm k (Pi.single (nd 5) 1) (θ x) :=
  slOrbitHom_upper θ hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) x

theorem xx_val_pair1 (x : k) :
    ((xx hθ (⟨1, by decide⟩ : Fin (Tag.rank .F4)) x : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single (nd 2) 1) x * e6Data_valid.xm k (Pi.single (nd 4) 1) (θ x) :=
  slOrbitHom_upper θ hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) x

theorem xx_val_fixed2 (x : fixedFieldE6 θ) :
    ((xx hθ (⟨2, by decide⟩ : Fin (Tag.rank .F4)) x : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single (nd 3) 1) (x : k) := by
  change (slFixedHom θ (a := nd 3) (by decide) (uSL x) : e6Data_valid.minGroup k) = _
  rw [slFixedHom_val, map_subtype_uSL_bt, slE_upper]

theorem xx_val_fixed3 (x : fixedFieldE6 θ) :
    ((xx hθ (⟨3, by decide⟩ : Fin (Tag.rank .F4)) x : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single (nd 1) 1) (x : k) := by
  change (slFixedHom θ (a := nd 1) (by decide) (uSL x) : e6Data_valid.minGroup k) = _
  rw [slFixedHom_val, map_subtype_uSL_bt, slE_upper]

theorem chi_pair {a b : Fin (Tag.rank .E6)} (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5))
    (u : Fin (Tag.rank .E6) → kˣ)
    (hc : torusHom k u * (e6Data_valid.xm k (Pi.single a 1) 1 * e6Data_valid.xm k (Pi.single b 1) (θ 1)) *
      (torusHom k u)⁻¹ = e6Data_valid.xm k (Pi.single a 1) 1 * e6Data_valid.xm k (Pi.single b 1) (θ 1)) :
    chi u (Pi.single a 1) = 1 ∧ chi u (Pi.single b 1) = 1 := by
  have hr : TwistedE6.rho (Pi.single a 1) = Pi.single b 1 := by
    rw [rho_single, rhoPerm_of_orbit hab]
  have hne : TwistedE6.rho (Pi.single a 1) ≠ Pi.single a 1 := by
    rw [hr]; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have e : torusHom k u * (e6Data_valid.xm k (Pi.single a 1) 1 * e6Data_valid.xm k (Pi.single b 1) (θ 1)) *
      (torusHom k u)⁻¹ = (torusHom k u * e6Data_valid.xm k (Pi.single a 1) 1 * (torusHom k u)⁻¹) *
        (torusHom k u * e6Data_valid.xm k (Pi.single b 1) (θ 1) * (torusHom k u)⁻¹) := by group
  rw [e, torusHom_conj_xm u (isRoot_single _ a), torusHom_conj_xm u (isRoot_single _ b)] at hc
  have hc' : e6Data_valid.xm k (Pi.single a 1) (chi u (Pi.single a 1) * 1) *
      e6Data_valid.xm k (TwistedE6.rho (Pi.single a 1)) (chi u (Pi.single b 1) * θ 1) =
      e6Data_valid.xm k (Pi.single a 1) 1 *
        e6Data_valid.xm k (TwistedE6.rho (Pi.single a 1)) (θ 1) := by
    rw [hr]; exact hc
  obtain ⟨h1, h2⟩ := xm_mul_xm_rho_inj (isRoot_single _ a) hne hc'
  refine ⟨by simpa using h1, ?_⟩
  have h3 : θ 1 = 1 := map_one θ
  rw [h3] at h2
  simpa using h2

theorem chi_fixed {a : Fin (Tag.rank .E6)} (u : Fin (Tag.rank .E6) → kˣ)
    (hc : torusHom k u * e6Data_valid.xm k (Pi.single a 1) 1 * (torusHom k u)⁻¹ =
      e6Data_valid.xm k (Pi.single a 1) 1) : chi u (Pi.single a 1) = 1 := by
  rw [torusHom_conj_xm u (isRoot_single _ a)] at hc
  have := e6Data_valid.xm_injective k (isRoot_single _ a) hc
  simpa using this

theorem tor_eq_torusHom {T : fixedGroup k θ} (hT : T ∈ Tor hθ) :
    ∃ u, torusHom k u = (T : e6Data_valid.minGroup k) := by
  have h1 : T ∈ ⨆ i, hHat k θ i := tor_le_hHat hθ hT
  have hle : (⨆ i, hHat k θ i) ≤ (torusHom k).range.comap (fixedGroup k θ).subtype :=
    iSup_le fun i x hx => by
      rw [hHat, Subgroup.mem_subgroupOf] at hx
      obtain ⟨u, -, hu⟩ := exists_torusHom_of_mem_hHatE θ hθ hx
      exact ⟨u, hu⟩
  exact hle h1

/-- a torus element commuting with all the simple root elements `xx j` is central -/
theorem tor_central {T : fixedGroup k θ} (hT : T ∈ Tor hθ)
    (hcomm : ∀ (j : Fin (Tag.rank .F4)) (x : Apar θ j), T * xx hθ j x * T⁻¹ = xx hθ j x) :
    T ∈ Subgroup.center (fixedGroup k θ) := by
  obtain ⟨u, hu⟩ := tor_eq_torusHom hθ hT
  have hval : ∀ (j : Fin (Tag.rank .F4)) (x : Apar θ j),
      torusHom k u * (xx hθ j x : e6Data_valid.minGroup k) * (torusHom k u)⁻¹ =
        (xx hθ j x : e6Data_valid.minGroup k) := by
    intro j x
    have := congrArg (fun g : fixedGroup k θ => (g : e6Data_valid.minGroup k)) (hcomm j x)
    simpa [← hu] using this
  have h0 := hval ⟨0, by decide⟩ (1 : k)
  have h1 := hval ⟨1, by decide⟩ (1 : k)
  have h2 := hval ⟨2, by decide⟩ (1 : fixedFieldE6 θ)
  have h3 := hval ⟨3, by decide⟩ (1 : fixedFieldE6 θ)
  rw [xx_val_pair0 hθ] at h0
  rw [xx_val_pair1 hθ] at h1
  rw [xx_val_fixed2 hθ] at h2
  rw [xx_val_fixed3 hθ] at h3
  have c0 := chi_pair (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) u h0
  have c1 := chi_pair (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) u h1
  have c2 := chi_fixed (a := nd 3) u (by simpa using h2)
  have c3 := chi_fixed (a := nd 1) u (by simpa using h3)
  have hall : ∀ i, chi u (Pi.single i 1) = 1 := by
    intro i
    fin_cases i
    · exact c0.1
    · exact c3
    · exact c1.1
    · exact c2
    · exact c1.2
    · exact c0.2
  refine Subgroup.mem_center_iff.2 fun g => Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hu]
  exact torusHom_central u hall g

end CFSG.LeanEval.Ore.TwistedE6Core
