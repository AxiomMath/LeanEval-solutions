module

public import LeanEval.Ore.Lie.TrialityD4.Fields
public import CFSG.LieType.Steinberg.CurtisDatum

/-!
# ³D₄ `GaussCore` fields, part A: membership and radical normalisation (item I1)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.TitsSimplicity
  CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

namespace A

theorem long_upper_mem (a : fixedField σ) :
    ((slLong σ hσ (sl2Upper a) : twistedGroup σ)) ∈ twistedRootGroup σ (Pi.single (ng 0) 1) := by
  rw [mem_twistedRootGroup, slLong_val, slLongE_upper]
  exact xPar_single_two_mem_twisted hσ a.2

theorem long_lower_mem (a : fixedField σ) :
    ((slLong σ hσ (sl2Lower a) : twistedGroup σ)) ∈ twistedRootGroup σ (-Pi.single (ng 0) 1) := by
  rw [mem_twistedRootGroup, slLong_val, slLongE_lower]
  exact xPar_neg_single_two_mem_twisted hσ a.2

theorem short_upper_mem (a : K) :
    ((slShort σ hσ (sl2Upper a) : twistedGroup σ)) ∈ twistedRootGroup σ (Pi.single (ng 1) 1) := by
  rw [mem_twistedRootGroup, slShort_upper]
  have := xOuter_mem σ (s := 1) (Or.inl rfl) (hσ a)
  rwa [one_smul] at this

theorem short_lower_mem (a : K) :
    ((slShort σ hσ (sl2Lower a) : twistedGroup σ)) ∈ twistedRootGroup σ (-Pi.single (ng 1) 1) := by
  rw [mem_twistedRootGroup, slShort_lower]
  have := xOuter_mem σ (s := -1) (Or.inr rfl) (hσ a)
  rwa [neg_one_smul] at this

theorem xx_mem_root (j) (a : Apar σ j) : xx hσ j a ∈ twistedRootGroup σ (Pi.single j 1) := by
  match j, a with
  | ⟨0, _⟩, a => exact long_upper_mem hσ a
  | ⟨1, _⟩, a => exact short_upper_mem hσ a

theorem yy_mem_root (j) (a : Apar σ j) : yy hσ j a ∈ twistedRootGroup σ (-Pi.single j 1) := by
  match j, a with
  | ⟨0, _⟩, a => exact long_lower_mem hσ a
  | ⟨1, _⟩, a => exact short_lower_mem hσ a

theorem single_isRoot (j : Fin (Tag.rank .G2)) : IsRoot .G2 (Pi.single j 1) := .basis j
theorem single_ht (j : Fin (Tag.rank .G2)) : ht (Pi.single j 1 : Fin (Tag.rank .G2) → ℤ) = 1 := by
  simp [ht, Finset.sum_pi_single']

theorem root_le_pos {β} (hβ : IsRoot .G2 β) (h : 0 < ht β) :
    twistedRootGroup σ β ≤ Pos (σ := σ) := by
  have : β ∈ {γ | γ ∈ (twistedDatum σ).roots ∧ 0 < ht γ} := by
    rw [twisted_setOf_pos_eq]; exact ⟨hβ, h⟩
  exact le_iSup₂_of_le (f := fun (γ : Fin (Tag.rank .G2) → ℤ) (_ : γ ∈ {γ | γ ∈ (twistedDatum σ).roots ∧ 0 < ht γ}) =>
    (twistedDatum σ).rootGroup γ) β this le_rfl

theorem root_le_neg {β} (hβ : IsRoot .G2 β) (h : ht β < 0) :
    twistedRootGroup σ β ≤ Neg (σ := σ) := by
  have : β ∈ {γ | γ ∈ (twistedDatum σ).roots ∧ ht γ < 0} := by
    rw [twisted_setOf_neg_eq]; exact ⟨hβ, h⟩
  exact le_iSup₂_of_le (f := fun (γ : Fin (Tag.rank .G2) → ℤ) (_ : γ ∈ {γ | γ ∈ (twistedDatum σ).roots ∧ ht γ < 0}) =>
    (twistedDatum σ).rootGroup γ) β this le_rfl

theorem xx_mem_pos (j) (a : Apar σ j) : xx hσ j a ∈ Pos (σ := σ) :=
  root_le_pos (single_isRoot j) (by rw [single_ht]; norm_num) (xx_mem_root hσ j a)

theorem yy_mem_neg (j) (a : Apar σ j) : yy hσ j a ∈ Neg (σ := σ) :=
  root_le_neg (by simpa using isRoot_neg_single _ j) (by simp [ht, Finset.sum_pi_single']) (yy_mem_root hσ j a)

theorem rad_le_pos (j) : Rad (σ := σ) j ≤ Pos := 
  iSup₂_le fun β hβ => root_le_pos hβ.1 hβ.2.1

theorem negrad_le_neg (j) : NegRad (σ := σ) j ≤ Neg :=
  iSup₂_le fun β hβ => root_le_neg hβ.1 hβ.2.1

open CFSG.LieType.SpecialLinear CFSG.LieType.Steinberg.Adjoint

theorem posExcept_iff (j) (β : Fin (Tag.rank .G2) → ℤ) :
    β ∈ (RootSystem.ofCartan (twistedDatum σ).isFiniteType (twistedDatum σ).divisible).posExcept j ↔
      (IsRoot .G2 β ∧ 0 < ht β ∧ β ≠ Pi.single j 1) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨isRoot_of_mem_twistedDatum_roots σ h1, h2, fun h => h3 (Or.inl h)⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : β ∈ (twistedDatum σ).roots := by rw [twistedDatum_roots]; exact h1
    refine ⟨⟨h1', h2⟩, ?_⟩
    rintro (h | h)
    · exact h3 h
    · have := eq_one_of_isRoot_nsmul (h ▸ h1 : IsRoot .G2 (2 • Pi.single j 1))
      omega

theorem rad_eq (j) : Rad (σ := σ) j = posUnipotentExcept (twistedDatum σ) j := by
  refine le_antisymm (iSup₂_le fun β hβ => ?_) (iSup₂_le fun β hβ => ?_)
  · exact rootGroup_le_posUnipotentExcept ((posExcept_iff j β).2 hβ)
  · exact le_iSup₂_of_le (f := fun (β : Fin (Tag.rank .G2) → ℤ) (_ : β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ 0 < ht β ∧ β ≠ Pi.single j 1}) => twistedRootGroup σ β) β ((posExcept_iff j β).1 hβ) le_rfl

theorem restrictEquiv_symm_HSL_long (t : Kˣ) :
    ((restrictEquiv (rootOperatorFamily d4) cartan_two_zero).symm (HSL (t : Kˣ)) :
      adjointGroup d4 K) = torusElement d4 K (nd 2) t := by
  have hm := torusElement_mem_rankOne (K := K) (nd 2) t
  have : (restrictEquiv (rootOperatorFamily d4) cartan_two_zero).symm (HSL (t : Kˣ)) =
      ⟨_, hm⟩ := by
    rw [MulEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    have := restrictHom_torusElement (K := K) cartan_two_zero t hm
    exact this.symm
  rw [this]

theorem restrictEquiv_symm_HSL_short (t : Kˣ) :
    ((restrictEquiv (rootOperatorFamily d4) cartan_zero_two).symm (HSL (t : Kˣ)) :
      adjointGroup d4 K) = torusElement d4 K (nd 0) t := by
  have hm := torusElement_mem_rankOne (K := K) (nd 0) t
  have : (restrictEquiv (rootOperatorFamily d4) cartan_zero_two).symm (HSL (t : Kˣ)) =
      ⟨_, hm⟩ := by
    rw [MulEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    have := restrictHom_torusElement (K := K) cartan_zero_two t hm
    exact this.symm
  rw [this]

theorem long_tt_mem (t : (fixedField σ)ˣ) : slLong σ hσ (HSL t) ∈ hHat σ (ng 0) := by
  rw [hHat, Subgroup.mem_subgroupOf]
  have e : Matrix.SpecialLinearGroup.map (fixedField σ).subtype (HSL t) =
      HSL (Units.map (fixedField σ).subtype.toMonoidHom t) :=
    Subtype.ext (by
      ext p q
      fin_cases p <;> fin_cases q <;> simp [coe_HSL])
  have e2 : ((slLong σ hσ (HSL t) : twistedGroup σ) : adjointGroup d4 K) =
      torusElement d4 K (nd 2) (Units.map (fixedField σ).subtype.toMonoidHom t) := by
    rw [slLong_val]
    simp only [slLongE, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e,
      Subgroup.coe_subtype]
    exact restrictEquiv_symm_HSL_long _
  rw [e2]
  have hfix : σ ((Units.map (fixedField σ).subtype.toMonoidHom t : Kˣ) : K) =
      ((Units.map (fixedField σ).subtype.toMonoidHom t : Kˣ) : K) := t.val.2
  exact ⟨⟨_, (mem_fixedUnits σ).2 hfix⟩, rfl⟩

theorem short_tt_mem (t : Kˣ) : slShort σ hσ (HSL t) ∈ hHat σ (ng 1) := by
  rw [hHat, Subgroup.mem_subgroupOf]
  have e2 : ((slShort σ hσ (HSL t) : twistedGroup σ) : adjointGroup d4 K) = hShortHom σ t := by
    have hm := torusElement_mem_rankOne (K := K) (nd 0) t
    have : (restrictEquiv (rootOperatorFamily d4) cartan_zero_two).symm (HSL (t : Kˣ)) =
        ⟨_, hm⟩ := by
      rw [MulEquiv.symm_apply_eq]
      exact Subtype.ext (restrictHom_torusElement (K := K) cartan_zero_two t hm).symm
    change phiShort σ ((restrictEquiv (rootOperatorFamily d4) cartan_zero_two).symm (HSL t)) = _
    rw [this]
    exact phiShort_torusElement σ t
  rw [e2]
  exact ⟨t, rfl⟩

theorem tt_mem_hHat (j) (t : (Apar σ j)ˣ) : tt hσ j t ∈ hHat σ j := by
  match j, t with
  | ⟨0, _⟩, t => exact long_tt_mem hσ t
  | ⟨1, _⟩, t => exact short_tt_mem hσ t

theorem negPosExcept_iff (j) (β : Fin (Tag.rank .G2) → ℤ) :
    β ∈ (RootSystem.ofCartan (twistedDatum σ).isFiniteType (twistedDatum σ).divisible).negExcept j ↔
      (IsRoot .G2 β ∧ ht β < 0 ∧ β ≠ -Pi.single j 1) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨isRoot_of_mem_twistedDatum_roots σ h1, h2, fun h => h3 (Or.inl h)⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : β ∈ (twistedDatum σ).roots := by rw [twistedDatum_roots]; exact h1
    refine ⟨⟨h1', h2⟩, ?_⟩
    rintro (h | h)
    · exact h3 h
    · have := eq_one_of_isRoot_nsmul (isRoot_neg_iff.1 (h ▸ h1 : IsRoot .G2 (-(2 • Pi.single j 1))))
      omega

theorem negrad_eq (j) : NegRad (σ := σ) j = negUnipotentExcept (twistedDatum σ) j := by
  refine le_antisymm (iSup₂_le fun β hβ => ?_) (iSup₂_le fun β hβ => ?_)
  · exact rootGroup_le_negUnipotentExcept ((negPosExcept_iff j β).2 hβ)
  · exact le_iSup₂_of_le (f := fun (β : Fin (Tag.rank .G2) → ℤ) (_ : β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ ht β < 0 ∧ β ≠ -Pi.single j 1}) => twistedRootGroup σ β) β ((negPosExcept_iff j β).1 hβ) le_rfl

theorem sl2_closure_uv (F : Type*) [Field F] :
    Subgroup.closure (Set.range (uSL (K := F)) ∪ Set.range (vSL (K := F))) = ⊤ := by
  set C := Subgroup.closure (Set.range (uSL (K := F)) ∪ Set.range (vSL (K := F)))
  have hU : ∀ c, uSL c ∈ C := fun c => Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)
  have hL : ∀ c, vSL c ∈ C := fun c => Subgroup.subset_closure (Or.inr ⟨c, rfl⟩)
  have hne : ∀ M : SL2 F, (M : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 → M ∈ C := by
    intro M hc
    obtain ⟨a, b, c, d, hm⟩ : ∃ a b c d : F, (M : Matrix (Fin 2) (Fin 2) F) = !![a, b; c, d] :=
      ⟨_, _, _, _, Matrix.eta_fin_two _⟩
    have hdet := M.2
    rw [hm, Matrix.det_fin_two_of] at hdet
    rw [hm] at hc
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one] at hc
    have hM : M = uSL ((a - 1) / c) * vSL c * uSL ((d - 1) / c) := by
      ext i j
      rw [hm]
      fin_cases i <;> fin_cases j <;>
        simp [coe_uSL, coe_vSL, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
        first | ring1 | linear_combination -hdet
    rw [hM]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  refine eq_top_iff.2 fun M _ => ?_
  by_cases hc : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
  · have hdet := M.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have ha : (M : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have h1 : vSL 1 * M ∈ C := hne _ (by
      simpa [coe_vSL, Matrix.mul_apply, Fin.sum_univ_two, hc] using ha)
    have h2 : M = (vSL 1)⁻¹ * (vSL 1 * M) := by group
    rw [h2]
    exact mul_mem (inv_mem (hL 1)) h1
  · exact hne M hc

theorem range_le_of_gen {F : Type*} [Field F] {G : Type*} [Group G] (φ : SL2 F →* G)
    (N : Subgroup G) (hu : ∀ a, φ (uSL a) ∈ N) (hv : ∀ a, φ (vSL a) ∈ N) : φ.range ≤ N := by
  rw [MonoidHom.range_eq_map, ← sl2_closure_uv F, Subgroup.map_le_iff_le_comap,
    Subgroup.closure_le]
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · exact hu a
  · exact hv a

include hσ in
theorem hHat_le_normalizer_pos (j) :
    (⨆ k, hHat σ k) ≤ Subgroup.normalizer (posUnipotentExcept (twistedDatum σ) j : Set (twistedGroup σ)) :=
  le_normalizer_iSup₂ fun h hh γ hγ y hy =>
    Subgroup.mem_iSup_of_mem γ (Subgroup.mem_iSup_of_mem hγ
      ((Subgroup.mem_normalizer_iff.mp
        (iSup_le_normalizer_rootGroup (twistedDatum_isCTGroupDatum σ hσ) hγ.1.1 hh) y).mp hy))

include hσ in
theorem tor_le_hHat : Tor hσ ≤ ⨆ k, hHat σ k :=
  iSup_le fun j => (Subgroup.closure_le _).2 (by
    rintro _ ⟨t, rfl⟩
    exact Subgroup.mem_iSup_of_mem j (tt_mem_hHat hσ j t))

include hσ in
theorem nHat_mem_normalizer_pos (j) :
    nHat σ j ∈ Subgroup.normalizer (posUnipotentExcept (twistedDatum σ) j : Set (twistedGroup σ)) := by
  have hct := twistedDatum_isCTGroupDatum σ hσ
  rw [Subgroup.mem_normalizer_iff]
  intro q
  refine ⟨fun hq => conj_n_mem_posUnipotentExcept hct j hq, fun hq => ?_⟩
  have h := inv_conj_n_mem_posUnipotentExcept hct j hq
  have e : q = (nHat σ j)⁻¹ * (nHat σ j * q * (nHat σ j)⁻¹) * nHat σ j := by group
  rw [e]
  exact h

theorem yy_mem_normalizer_pos (j) (a : Apar σ j) :
    yy hσ j a ∈ Subgroup.normalizer (posUnipotentExcept (twistedDatum σ) j : Set (twistedGroup σ)) := by
  have hct := twistedDatum_isCTGroupDatum σ hσ
  have hext := twistedDatum_steinbergExtras σ hσ
  have hy : yy hσ j a ∈ (twistedDatum σ).rootGroup (-Pi.single j 1) := yy_mem_root hσ j a
  have hx : nHat σ j * yy hσ j a * (nHat σ j)⁻¹ ∈ Subgroup.normalizer
      (posUnipotentExcept (twistedDatum σ) j : Set (twistedGroup σ)) :=
    rootGroup_single_le_normalizer hext j (conj_n_mem_rootGroup_pos hct j hy)
  have hn := nHat_mem_normalizer_pos hσ j
  have e : yy hσ j a = (nHat σ j)⁻¹ * (nHat σ j * yy hσ j a * (nHat σ j)⁻¹) * nHat σ j := by
    group
  rw [e]
  exact mul_mem (mul_mem (inv_mem hn) hx) hn

theorem levi_le_normalizer_pos (j) :
    Levi hσ j ≤ Subgroup.normalizer (Rad (σ := σ) j : Set (twistedGroup σ)) := by
  rw [rad_eq]
  have hext := twistedDatum_steinbergExtras σ hσ
  refine sup_le (range_le_of_gen _ _ (fun a => ?_) (fun a => ?_)) ?_
  · exact rootGroup_single_le_normalizer hext j (xx_mem_root hσ j a)
  · exact yy_mem_normalizer_pos hσ j a
  · exact (tor_le_hHat hσ).trans (hHat_le_normalizer_pos hσ j)

theorem conj_rad (j) {u q : twistedGroup σ} (hu : u ∈ Levi hσ j) (hq : q ∈ Rad j) :
    u * q * u⁻¹ ∈ Rad j :=
  (Subgroup.mem_normalizer_iff.mp (levi_le_normalizer_pos hσ j hu) q).mp hq

theorem levi_le_normalizer_neg (j) :
    Levi hσ j ≤ Subgroup.normalizer (NegRad (σ := σ) j : Set (twistedGroup σ)) := by
  rw [negrad_eq]
  have hct := twistedDatum_isCTGroupDatum σ hσ
  have hext := twistedDatum_steinbergExtras σ hσ
  refine sup_le (range_le_of_gen _ _ (fun a => ?_) (fun a => ?_)) ?_
  · exact rootGroup_single_le_normalizer_negExcept hext j (xx_mem_root hσ j a)
  · exact rootGroup_neg_single_le_normalizer_negExcept hext j (yy_mem_root hσ j a)
  · exact (tor_le_hHat hσ).trans (iSup_le_normalizer_negUnipotentExcept hct j)

theorem conj_negrad (j) {u q : twistedGroup σ} (hu : u ∈ Levi hσ j) (hq : q ∈ NegRad j) :
    u * q * u⁻¹ ∈ NegRad j :=
  (Subgroup.mem_normalizer_iff.mp (levi_le_normalizer_neg hσ j hu) q).mp hq

theorem xx_mem_rad {j k : Fin (Tag.rank .G2)} (hkj : k ≠ j) (c : Apar σ k) :
    xx hσ k c ∈ Rad j :=
  le_iSup₂_of_le (f := fun (β : Fin (Tag.rank .G2) → ℤ) (_ : β ∈ {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ 0 < ht β ∧ β ≠ Pi.single j 1}) => twistedRootGroup σ β)
    (Pi.single k 1) ⟨single_isRoot k, by rw [single_ht]; norm_num, fun h => by
      have := congrFun h k
      simp [Pi.single_apply, hkj] at this⟩ le_rfl (xx_mem_root hσ k c)

end A

end CFSG.LeanEval.Ore.TrialityD4Core
