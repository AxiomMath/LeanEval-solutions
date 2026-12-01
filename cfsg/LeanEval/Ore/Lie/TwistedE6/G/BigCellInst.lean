module

public import LeanEval.Ore.Lie.TwistedE6.G.Helpers
public import LeanEval.Ore.Lie.TwistedE6.G.Inst
public import LeanEval.Ore.Lie.GaussAbstract.BigCell

/-!
# ²E₆ item I3(A): the big cell

Every element of `fixedGroup k θ` has a conjugate in `U⁻ · T · U⁺`, from the abstract
`GaussCore.bigcell_conj`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open scoped Pointwise

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Universal MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem map_subtype_vSL (c : fixedFieldE6 θ) :
    Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (vSL c) = slLower k (c : k) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases x <;> fin_cases y <;> simp [coe_vSL, slLower, RingHom.mapMatrix_apply]

theorem yy_surj (j : Fin (Tag.rank .F4)) {g : fixedGroup k θ}
    (hg : g ∈ twistedRootGroup k θ (-Pi.single (fnode j) 1)) : ∃ c : Apar θ j, yy hθ j c = g := by
  match j, hg with
  | ⟨0, _⟩, hg =>
    have hρ : rhoPerm (nd 0) = nd 5 := rfl
    have hne : TwistedE6.rho (-Pi.single (nd 0) 1) ≠ -Pi.single (nd 0) 1 := by
      rw [rho_neg_single, hρ]; decide
    have hg' : g ∈ twistedRootGroup k θ (proj (-Pi.single (nd 0) 1)) := by
      rw [proj_neg_single]; exact hg
    obtain ⟨c, hc⟩ := (mem_twistedRootGroup_iff_of_pair θ (isRoot_neg_single _ (nd 0)) rfl hne g).1 hg'
    refine ⟨c, Subtype.ext ?_⟩
    change (slOrbitHom θ hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) (slLower k c) :
      e6Data_valid.minGroup k) = _
    rw [slOrbitHom_lower, hc, rho_neg_single, hρ, twistSign_neg_single, Int.cast_one, one_mul]
  | ⟨1, _⟩, hg =>
    have hρ : rhoPerm (nd 2) = nd 4 := rfl
    have hne : TwistedE6.rho (-Pi.single (nd 2) 1) ≠ -Pi.single (nd 2) 1 := by
      rw [rho_neg_single, hρ]; decide
    have hg' : g ∈ twistedRootGroup k θ (proj (-Pi.single (nd 2) 1)) := by
      rw [proj_neg_single]; exact hg
    obtain ⟨c, hc⟩ := (mem_twistedRootGroup_iff_of_pair θ (isRoot_neg_single _ (nd 2)) rfl hne g).1 hg'
    refine ⟨c, Subtype.ext ?_⟩
    change (slOrbitHom θ hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) (slLower k c) :
      e6Data_valid.minGroup k) = _
    rw [slOrbitHom_lower, hc, rho_neg_single, hρ, twistSign_neg_single, Int.cast_one, one_mul]
  | ⟨2, _⟩, hg =>
    have hfix : TwistedE6.rho (-Pi.single (nd 3) 1) = -Pi.single (nd 3) 1 := by
      rw [rho_neg_single]; rfl
    have hg' : g ∈ twistedRootGroup k θ (proj (-Pi.single (nd 3) 1)) := by
      rw [proj_neg_single]; exact hg
    obtain ⟨c, hc, hgc⟩ := (mem_twistedRootGroup_iff_of_fixed θ (isRoot_neg_single _ (nd 3)) rfl
      hfix g).1 hg'
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    change (slFixedHom θ (a := nd 3) (by decide) (vSL (⟨c, hc⟩ : fixedFieldE6 θ)) :
      e6Data_valid.minGroup k) = _
    rw [slFixedHom_val, map_subtype_vSL, slE_lower, hgc]
  | ⟨3, _⟩, hg =>
    have hfix : TwistedE6.rho (-Pi.single (nd 1) 1) = -Pi.single (nd 1) 1 := by
      rw [rho_neg_single]; rfl
    have hg' : g ∈ twistedRootGroup k θ (proj (-Pi.single (nd 1) 1)) := by
      rw [proj_neg_single]; exact hg
    obtain ⟨c, hc, hgc⟩ := (mem_twistedRootGroup_iff_of_fixed θ (isRoot_neg_single _ (nd 1)) rfl
      hfix g).1 hg'
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    change (slFixedHom θ (a := nd 1) (by decide) (vSL (⟨c, hc⟩ : fixedFieldE6 θ)) :
      e6Data_valid.minGroup k) = _
    rw [slFixedHom_val, map_subtype_vSL, slE_lower, hgc]

theorem fnode_fnode (i : Fin (Tag.rank .F4)) : fnode (fnode i) = i := by
  apply Fin.ext
  have := i.2
  change 3 - (3 - i.val) = i.val
  change i.val < 4 at this
  omega

theorem root_le_pos {β} (hβ : IsRoot .F4 β) (h : 0 < ht β) :
    twistedRootGroup k θ β ≤ Pos (θ := θ) := by
  have : β ∈ {γ | γ ∈ (twistedDatum k θ).roots ∧ 0 < ht γ} := by
    rw [twisted_setOf_pos_eq]; exact ⟨hβ, h⟩
  exact le_iSup₂_of_le (f := fun (γ : Fin (Tag.rank .F4) → ℤ)
    (_ : γ ∈ {γ | γ ∈ (twistedDatum k θ).roots ∧ 0 < ht γ}) =>
    (twistedDatum k θ).rootGroup γ) β this le_rfl

theorem rankOne_le_closure (i : Fin (Tag.rank .F4)) :
    rankOne (twistedRootGroup k θ) i ≤ Subgroup.closure ((Pos (θ := θ) : Set (fixedGroup k θ)) ∪
      Set.range (fun p : Σ j, Apar θ j => yy hθ p.1 p.2)) := by
  refine sup_le (fun x hx => Subgroup.subset_closure (Or.inl ?_)) (fun x hx => ?_)
  · exact root_le_pos (.basis i) (by simp [ht, Finset.sum_pi_single']) hx
  · have hx' : x ∈ twistedRootGroup k θ (-Pi.single (fnode (fnode i)) 1) := by
      rw [fnode_fnode]; exact hx
    obtain ⟨c, rfl⟩ := yy_surj hθ (fnode i) hx'
    exact Subgroup.subset_closure (Or.inr ⟨⟨fnode i, c⟩, rfl⟩)

theorem e6t_hgen : Subgroup.closure ((Pos (θ := θ) : Set (fixedGroup k θ)) ∪
      Set.range (fun p : Σ j, Apar θ j => yy hθ p.1 p.2)) = ⊤ := by
  set C := Subgroup.closure ((Pos (θ := θ) : Set (fixedGroup k θ)) ∪
      Set.range (fun p : Σ j, Apar θ j => yy hθ p.1 p.2)) with hC
  have hct := twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)
  rw [eq_top_iff, ← closure_borel_union_range hct, Subgroup.closure_le]
  rintro x (hx | ⟨i, rfl⟩)
  · have hx' : x ∈ (borel (twistedDatum k θ) (hHat k θ) : Subgroup (fixedGroup k θ)) := hx
    obtain ⟨t, ht, u, hu, rfl⟩ : ∃ t ∈ (⨆ i, hHat k θ i : Subgroup (fixedGroup k θ)),
        ∃ u ∈ Pos (θ := θ), x = t * u := by
      have this : x ∈ (borel (twistedDatum k θ) (hHat k θ) : Set (fixedGroup k θ)) := hx'
      rw [coe_borel hct] at this
      obtain ⟨t, ht, u, hu, e⟩ := Set.mem_mul.1 this
      exact ⟨t, ht, u, hu, e.symm⟩
    refine mul_mem ?_ (Subgroup.subset_closure (Or.inl hu))
    have hle : (⨆ i, hHat k θ i : Subgroup (fixedGroup k θ)) ≤ C :=
      iSup_le fun i => (hHat_le_rankOne θ hθ i).trans (rankOne_le_closure hθ i)
    exact hle ht
  · exact rankOne_le_closure hθ i (nHat_mem_rankOne θ hθ i)

theorem e6t_hTP : ∀ t ∈ Tor hθ, ∀ u ∈ Pos (θ := θ), t * u * t⁻¹ ∈ Pos (θ := θ) := by
  intro t ht u hu
  have hct := twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)
  have h1 : t ∈ borel (twistedDatum k θ) (hHat k θ) := iSup_le_borel (tor_le_hHat hθ ht)
  have h2 := borel_le_normalizer_posUnipotent hct h1
  exact (Subgroup.mem_normalizer_iff.1 h2 u).1 hu

theorem card_ge_three [Finite k] (hq : 5 ≤ Nat.card (fixedFieldE6 θ)) (j : Fin (Tag.rank .F4)) :
    3 ≤ Nat.card (Apar θ j) := by
  have hle : Nat.card (fixedFieldE6 θ) ≤ Nat.card k :=
    Nat.card_le_card_of_injective (fun x : fixedFieldE6 θ => (x : k)) Subtype.val_injective
  match j with
  | ⟨0, _⟩ => exact le_trans (by norm_num) (le_trans hq hle)
  | ⟨1, _⟩ => exact le_trans (by norm_num) (le_trans hq hle)
  | ⟨2, _⟩ => exact le_trans (by norm_num) hq
  | ⟨3, _⟩ => exact le_trans (by norm_num) hq

/-- **Item I3(A).**  Every element is conjugate into `U⁻ · T · U⁺`. -/
theorem e6t_bigcell [Finite k] (hq : 5 ≤ Nat.card (fixedFieldE6 θ)) (g : fixedGroup k θ) :
    ∃ kk : fixedGroup k θ, ∃ V T U : fixedGroup k θ,
      kk * g * kk⁻¹ = V * T * U ∧ V ∈ Neg (θ := θ) ∧ T ∈ Tor hθ ∧ U ∈ Pos (θ := θ) := by
  haveI : ∀ j, Finite (Apar θ j) := instFiniteApar θ
  exact GaussCore.bigcell_conj (D := e6tCore hθ (fun _ _ => 0)) (card_ge_three hq)
    (e6t_hTP hθ) (e6t_hgen hθ) g

end CFSG.LeanEval.Ore.TwistedE6Core
