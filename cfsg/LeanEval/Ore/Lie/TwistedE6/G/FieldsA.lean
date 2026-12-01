module

public import LeanEval.Ore.Lie.TwistedE6.G.Fields
public import CFSG.LieType.Steinberg.CurtisDatum

/-!
# ²E₆ `GaussCore` fields, part A: root-group membership (item FA)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
open MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

namespace A

theorem orb_up {a b : Fin (Tag.rank .E6)} (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5))
    {i : Fin (Tag.rank .F4)} (hi : orbitMap a = i) (c : k) : slOrbitHom θ hθ hab (uSL c) ∈ twistedRootGroup k θ (Pi.single i 1) := by
  subst hi
  have hρ := rhoPerm_of_orbit hab
  have hne : TwistedE6.rho (Pi.single a 1) ≠ Pi.single a 1 := by
    rw [TwistedE6.rho_single, hρ]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [← proj_single]
  refine (mem_twistedRootGroup_iff_of_pair θ (isRoot_single _ a) rfl hne _).2 ⟨c, ?_⟩
  rw [show uSL c = slUpper k c from rfl, slOrbitHom_upper, TwistedE6.rho_single, hρ, twistSign_single, Int.cast_one, one_mul]

theorem orb_low {a b : Fin (Tag.rank .E6)} (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5))
    {i : Fin (Tag.rank .F4)} (hi : orbitMap a = i) (c : k) : slOrbitHom θ hθ hab (vSL c) ∈ twistedRootGroup k θ (-Pi.single i 1) := by
  subst hi
  have hρ := rhoPerm_of_orbit hab
  have hne : TwistedE6.rho (-Pi.single a 1) ≠ -Pi.single a 1 := by
    rw [TwistedE6.rho_neg_single, hρ]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [← proj_neg_single]
  refine (mem_twistedRootGroup_iff_of_pair θ (isRoot_neg_single _ a) rfl hne _).2 ⟨c, ?_⟩
  rw [show vSL c = slLower k c from rfl, slOrbitHom_lower, TwistedE6.rho_neg_single, hρ,
    twistSign_neg_single, Int.cast_one, one_mul]

theorem map_uSL (a : fixedFieldE6 θ) :
    Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (uSL a) = slUpper k (a : k) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  fin_cases x <;> fin_cases y <;> simp [uSL, slUpper]

theorem map_vSL (a : fixedFieldE6 θ) :
    Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (vSL a) = slLower k (a : k) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  fin_cases x <;> fin_cases y <;> simp [vSL, slLower]

theorem fix_up {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a)
    {i : Fin (Tag.rank .F4)} (hi : orbitMap a = i) (c : fixedFieldE6 θ) :
    slFixedHom θ ha (uSL c) ∈ twistedRootGroup k θ (Pi.single i 1) := by
  subst hi
  have h1 : TwistedE6.rho (Pi.single a 1) = Pi.single a 1 := by rw [TwistedE6.rho_single, ha]
  rw [← proj_single]
  refine (mem_twistedRootGroup_iff_of_fixed θ (isRoot_single _ a) rfl h1 _).2 ⟨c, c.2, ?_⟩
  rw [slFixedHom_val, map_uSL, slE_upper]

theorem fix_low {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a)
    {i : Fin (Tag.rank .F4)} (hi : orbitMap a = i) (c : fixedFieldE6 θ) :
    slFixedHom θ ha (vSL c) ∈ twistedRootGroup k θ (-Pi.single i 1) := by
  subst hi
  have h1 : TwistedE6.rho (-Pi.single a 1) = -Pi.single a 1 := by rw [TwistedE6.rho_neg_single, ha]
  rw [← proj_neg_single]
  refine (mem_twistedRootGroup_iff_of_fixed θ (isRoot_neg_single _ a) rfl h1 _).2 ⟨c, c.2, ?_⟩
  rw [slFixedHom_val, map_vSL, slE_lower]

theorem xx_mem_root (j) (a : Apar θ j) :
    xx hθ j a ∈ twistedRootGroup k θ (Pi.single (fnode j) 1) := by
  match j, a with
  | ⟨0, _⟩, a => exact orb_up hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) (i := ⟨3, by decide⟩) (by decide) a
  | ⟨1, _⟩, a => exact orb_up hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) (i := ⟨2, by decide⟩) (by decide) a
  | ⟨2, _⟩, a => exact fix_up (a := nd 3) (by decide) (i := ⟨1, by decide⟩) (by decide) a
  | ⟨3, _⟩, a => exact fix_up (a := nd 1) (by decide) (i := ⟨0, by decide⟩) (by decide) a

theorem yy_mem_root (j) (a : Apar θ j) :
    yy hθ j a ∈ twistedRootGroup k θ (-Pi.single (fnode j) 1) := by
  match j, a with
  | ⟨0, _⟩, a => exact orb_low hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) (i := ⟨3, by decide⟩) (by decide) a
  | ⟨1, _⟩, a => exact orb_low hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) (i := ⟨2, by decide⟩) (by decide) a
  | ⟨2, _⟩, a => exact fix_low (a := nd 3) (by decide) (i := ⟨1, by decide⟩) (by decide) a
  | ⟨3, _⟩, a => exact fix_low (a := nd 1) (by decide) (i := ⟨0, by decide⟩) (by decide) a

theorem single_isRoot (j : Fin (Tag.rank .F4)) : IsRoot .F4 (Pi.single j 1) := .basis j
theorem single_ht (j : Fin (Tag.rank .F4)) : ht (Pi.single j 1 : Fin (Tag.rank .F4) → ℤ) = 1 := by
  simp [ht, Finset.sum_pi_single']

theorem root_le_pos {β} (hβ : IsRoot .F4 β) (h : 0 < ht β) :
    twistedRootGroup k θ β ≤ Pos (θ := θ) := by
  have : β ∈ {γ | γ ∈ (twistedDatum k θ).roots ∧ 0 < ht γ} := by
    rw [twisted_setOf_pos_eq]; exact ⟨hβ, h⟩
  exact le_iSup₂_of_le (f := fun (γ : Fin (Tag.rank .F4) → ℤ)
    (_ : γ ∈ {γ | γ ∈ (twistedDatum k θ).roots ∧ 0 < ht γ}) =>
    (twistedDatum k θ).rootGroup γ) β this le_rfl

theorem root_le_neg {β} (hβ : IsRoot .F4 β) (h : ht β < 0) :
    twistedRootGroup k θ β ≤ Neg (θ := θ) := by
  have : β ∈ {γ | γ ∈ (twistedDatum k θ).roots ∧ ht γ < 0} := by
    rw [twisted_setOf_neg_eq]; exact ⟨hβ, h⟩
  exact le_iSup₂_of_le (f := fun (γ : Fin (Tag.rank .F4) → ℤ)
    (_ : γ ∈ {γ | γ ∈ (twistedDatum k θ).roots ∧ ht γ < 0}) =>
    (twistedDatum k θ).rootGroup γ) β this le_rfl

theorem xx_mem_pos (j) (a : Apar θ j) : xx hθ j a ∈ Pos (θ := θ) :=
  root_le_pos (single_isRoot _) (by rw [single_ht]; norm_num) (xx_mem_root hθ j a)

theorem yy_mem_neg (j) (a : Apar θ j) : yy hθ j a ∈ Neg (θ := θ) :=
  root_le_neg (by simpa using isRoot_neg_single _ (fnode j)) (by simp [ht, Finset.sum_pi_single'])
    (yy_mem_root hθ j a)

theorem rad_le_pos (j) : Rad (θ := θ) j ≤ Pos :=
  iSup₂_le fun β hβ => root_le_pos hβ.1 hβ.2.1

theorem negrad_le_neg (j) : NegRad (θ := θ) j ≤ Neg :=
  iSup₂_le fun β hβ => root_le_neg hβ.1 hβ.2.1

theorem xx_mem_rad {j k' : Fin (Tag.rank .F4)} (hkj : k' ≠ j) (c : Apar θ k') :
    xx hθ k' c ∈ Rad (θ := θ) j :=
  le_iSup₂_of_le (f := fun (β : Fin (Tag.rank .F4) → ℤ)
    (_ : β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ 0 < ht β ∧ β ≠ Pi.single (fnode j) 1}) =>
    twistedRootGroup k θ β)
    (Pi.single (fnode k') 1) ⟨single_isRoot _, by rw [single_ht]; norm_num, fun h => by
      have h2 := congrFun h (fnode k')
      have : fnode k' ≠ fnode j := fun e => hkj (by
        have := congrArg Fin.val e; simp only [fnode] at this
        have h1 : k'.val < 4 := k'.2
        have h2 : j.val < 4 := j.2
        exact Fin.ext (by omega))
      simp [Pi.single_apply, this] at h2⟩ le_rfl (xx_mem_root hθ k' c)

end A

end CFSG.LeanEval.Ore.TwistedE6Core
