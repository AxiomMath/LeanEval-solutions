module

public import LeanEval.Ore.Lie.TrialityD4.Fields
public import CFSG.ClassicalInvolution.ModelFacts.G2D4TD4Tori
public import CFSG.LieType.Steinberg.Bruhat
public import CFSG.LieType.SpecialLinear.CurtisDatum.NegExcept

/-!
# ³D₄ `GaussCore` fields, part B (torus and radical decompositions)

Same statements as the sorried lemmas of `Fields.lean`: `tor_comm`, `tor_conj`, `hge_decomp`,
`pos_decomp`, `neg_decomp`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.FieldsB

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.TitsSimplicity
  CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem
  CFSG.LieType.SpecialLinear CFSG.LieType.Steinberg.Adjoint CFSG.ClassicalInvolution.G2D4Models CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

open scoped commutatorElement

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- elements whose image in the adjoint model is a root-diagonal element -/
def diagSub (σ : K →+* K) : Subgroup (twistedGroup σ) :=
  (rootDiagUnitHom (τ := d4) (K := K)).range.comap (twistedIncl σ)

theorem tt_mem_diagSub (j) (t : (Apar σ j)ˣ) : tt hσ j t ∈ diagSub σ := by
  match j, t with
  | ⟨0, _⟩, t =>
    exact ⟨_, twistedIncl_slLong_HSL hσ t |>.symm⟩
  | ⟨1, _⟩, t =>
    exact ⟨_, twistedIncl_slShort_HSL hσ t |>.symm⟩

theorem tor_le_diagSub : Tor hσ ≤ diagSub σ :=
  iSup_le fun j => (Subgroup.closure_le _).2 (by
    rintro _ ⟨t, rfl⟩
    exact tt_mem_diagSub hσ j t)

theorem tor_comm {a b : twistedGroup σ} (ha : a ∈ Tor hσ) (hb : b ∈ Tor hσ) : a * b = b * a := by
  obtain ⟨x, hx⟩ := tor_le_diagSub hσ ha
  obtain ⟨y, hy⟩ := tor_le_diagSub hσ hb
  apply twistedIncl_injective σ
  rw [map_mul, map_mul, ← hx, ← hy]
  change rootDiagUnit d4 x * rootDiagUnit d4 y = rootDiagUnit d4 y * rootDiagUnit d4 x
  rw [← rootDiagUnit_mul, ← rootDiagUnit_mul, mul_comm]

theorem tor_conj (j) {T : twistedGroup σ} (hT : T ∈ Tor hσ) :
    (∃ ε : (Apar σ j)ˣ, ∀ c, T * xx hσ j c * T⁻¹ = xx hσ j ((ε : Apar σ j) * c)) ∧
    (∃ ε : (Apar σ j)ˣ, ∀ c, T * yy hσ j c * T⁻¹ = yy hσ j ((ε : Apar σ j) * c)) := by
  obtain ⟨b, hb⟩ := tor_le_diagSub hσ hT
  have hb' : twistedIncl σ T = rootDiagUnit d4 b := hb.symm
  match j with
  | ⟨0, _⟩ =>
    obtain ⟨s, -, hs⟩ := torus_conj_slLong hσ hb'
    refine ⟨⟨s, fun c => ?_⟩, ⟨s⁻¹, fun c => ?_⟩⟩
    · change T * slLong σ hσ (uSL c) * T⁻¹ = slLong σ hσ (uSL _)
      rw [hs]; exact congrArg (slLong σ hσ) (glConjSL_diag_uSL _ _)
    · change T * slLong σ hσ (vSL c) * T⁻¹ = slLong σ hσ (vSL _)
      rw [hs]; exact congrArg (slLong σ hσ) (glConjSL_diag_vSL _ _)
  | ⟨1, _⟩ =>
    obtain ⟨s, -, hs⟩ := torus_conj_slShort hσ hb'
    refine ⟨⟨s, fun c => ?_⟩, ⟨s⁻¹, fun c => ?_⟩⟩
    · change T * slShort σ hσ (uSL c) * T⁻¹ = slShort σ hσ (uSL _)
      rw [hs]; exact congrArg (slShort σ hσ) (glConjSL_diag_uSL _ _)
    · change T * slShort σ hσ (vSL c) * T⁻¹ = slShort σ hσ (vSL _)
      rw [hs]; exact congrArg (slShort σ hσ) (glConjSL_diag_vSL _ _)

theorem hge_decomp (j : Fin (Tag.rank .G2)) {t : twistedGroup σ} (ht : t ∈ Hge hσ j.val) :
    ∃ s : (Apar σ j)ˣ, ∃ T1 ∈ Hge hσ (j.val + 1), t = tt hσ j s * T1 := by
  have hH : Hge hσ (j.val + 1) ≤ Tor hσ := hge_le_tor hσ _
  have hc : ∀ (s : (Apar σ j)ˣ) {T : twistedGroup σ}, T ∈ Tor hσ → tt hσ j s * T = T * tt hσ j s :=
    fun s T hT => tor_comm hσ (tt_mem_tor hσ j s) hT
  let S : Subgroup (twistedGroup σ) :=
    { carrier := {t | ∃ s : (Apar σ j)ˣ, ∃ T1 ∈ Hge hσ (j.val + 1), t = tt hσ j s * T1}
      one_mem' := ⟨1, 1, Subgroup.one_mem _, by simp [tt_one]⟩
      mul_mem' := by
        rintro _ _ ⟨s, T, hT, rfl⟩ ⟨s', T', hT', rfl⟩
        refine ⟨s * s', T * T', Subgroup.mul_mem _ hT hT', ?_⟩
        rw [tt_mul]
        calc tt hσ j s * T * (tt hσ j s' * T') = tt hσ j s * (T * tt hσ j s') * T' := by group
          _ = tt hσ j s * (tt hσ j s' * T) * T' := by rw [← hc s' (hH hT)]
          _ = _ := by group
      inv_mem' := by
        rintro _ ⟨s, T, hT, rfl⟩
        refine ⟨s⁻¹, T⁻¹, Subgroup.inv_mem _ hT, ?_⟩
        have h1 : tt hσ j s⁻¹ = (tt hσ j s)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← tt_mul, inv_mul_cancel, tt_one]
        rw [h1, mul_inv_rev]
        exact (Commute.inv_inv (hc s (hH hT))).eq.symm }
  have key : Hge hσ j.val ≤ S := by
    refine iSup₂_le fun l hl => (Subgroup.closure_le _).2 ?_
    rintro _ ⟨u, rfl⟩
    rcases hl.eq_or_lt with h | h
    · have : l = j := Fin.ext h.symm
      subst this
      exact ⟨u, 1, Subgroup.one_mem _, by simp⟩
    · refine ⟨1, tt hσ l u, ?_, by simp [tt_one]⟩
      refine le_iSup₂_of_le (f := fun (l : Fin (Tag.rank .G2)) (_ : j.val + 1 ≤ l.val) =>
        Subgroup.closure (Set.range (tt hσ l))) l h le_rfl
        (Subgroup.subset_closure (Set.mem_range_self u))
  exact key ht

theorem two_smul_not_root (j : Fin (Tag.rank .G2)) :
    ¬ IsRoot .G2 (2 • (Pi.single j 1 : Fin (Tag.rank .G2) → ℤ)) := fun h =>
  absurd (eq_one_of_isRoot_nsmul h) (by norm_num)

theorem rad_eq (j : Fin (Tag.rank .G2)) :
    Rad (σ := σ) j = posUnipotentExcept (twistedDatum σ) j := by
  unfold Rad posUnipotentExcept
  have : {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ 0 < ht β ∧ β ≠ Pi.single j 1} =
      (RootSystem.ofCartan (twistedDatum σ).isFiniteType (twistedDatum σ).divisible).posExcept j := by
    ext β
    have hR : β ∈ (twistedDatum σ).roots ↔ IsRoot .G2 β := by rw [twistedDatum_roots]; rfl
    constructor
    · rintro ⟨hr, hp, hne⟩
      refine ⟨⟨hR.2 hr, hp⟩, ?_⟩
      rintro (h | h)
      · exact hne h
      · exact two_smul_not_root j (h ▸ hr)
    · rintro ⟨⟨hr, hp⟩, hn⟩
      exact ⟨hR.1 hr, hp, fun h => hn (Or.inl h)⟩
  rw [this]
  rfl

include hσ in
theorem root_single_eq (j : Fin (Tag.rank .G2)) {u : twistedGroup σ}
    (hu : u ∈ twistedRootGroup σ (Pi.single j 1)) : ∃ b : Apar σ j, u = xx hσ j b := by
  match j with
  | ⟨0, _⟩ =>
    obtain ⟨c, hc, huc⟩ := (mem_twistedRootSubgroupD4_iff_of_fixed hσ (isRoot_single d4 (nd 2))
      proj_single_two rho_single_two (u : adjointGroup d4 K)).1 ((mem_twistedRootGroup σ).1 hu)
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    change (u : adjointGroup d4 K) = (slLong σ hσ (uSL _) : adjointGroup d4 K)
    rw [slLong_val]
    exact huc.trans (slLongE_upper σ ⟨c, hc⟩).symm
  | ⟨1, _⟩ =>
    obtain ⟨c, hc⟩ := (mem_twistedRootSubgroupD4_iff_of_orbit hσ (isRoot_single d4 (nd 0))
      proj_single_zero rho_single_zero_ne (u : adjointGroup d4 K)).1 ((mem_twistedRootGroup σ).1 hu)
    refine ⟨c, Subtype.ext ?_⟩
    change (u : adjointGroup d4 K) = (slShort σ hσ (uSL _) : adjointGroup d4 K)
    rw [hc, xOrbit_single]
    exact (slShort_upper hσ c).symm

include hσ in
theorem pos_decomp (j) {U : twistedGroup σ} (hU : U ∈ Pos (σ := σ)) :
    ∃ q ∈ Rad j, ∃ b : Apar σ j, U = q * xx hσ j b := by
  have hext := twistedDatum_steinbergExtras σ hσ
  have h : U ∈ (posUnipotent (twistedDatum σ) : Subgroup (twistedGroup σ)) := hU
  rw [posUnipotent_eq_sup hext j, ← SetLike.mem_coe,
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ (rootGroup_single_le_normalizer hext j),
    Set.mem_mul] at h
  obtain ⟨q, hq, x, hx, rfl⟩ := h
  obtain ⟨b, rfl⟩ := root_single_eq hσ j hx
  exact ⟨q, by rw [rad_eq]; exact hq, b, rfl⟩

theorem negrad_eq (j : Fin (Tag.rank .G2)) :
    NegRad (σ := σ) j = negUnipotentExcept (twistedDatum σ) j := by
  unfold NegRad negUnipotentExcept
  have : {β : Fin (Tag.rank .G2) → ℤ | IsRoot .G2 β ∧ ht β < 0 ∧ β ≠ -Pi.single j 1} =
      (RootSystem.ofCartan (twistedDatum σ).isFiniteType (twistedDatum σ).divisible).negExcept j := by
    ext β
    have hR : β ∈ (twistedDatum σ).roots ↔ IsRoot .G2 β := by rw [twistedDatum_roots]; rfl
    constructor
    · rintro ⟨hr, hp, hne⟩
      refine ⟨⟨hR.2 hr, hp⟩, ?_⟩
      rintro (h | h)
      · exact hne h
      · refine two_smul_not_root j ?_
        have := IsRoot.neg hr
        rwa [show β = -(2 • Pi.single j 1) from h, neg_neg] at this
    · rintro ⟨⟨hr, hp⟩, hn⟩
      exact ⟨hR.1 hr, hp, fun h => hn (Or.inl h)⟩
  rw [this]
  rfl

theorem neg_single_nonpos {n : ℕ} (j : Fin n) : (-Pi.single j 1 : Fin n → ℤ) ≤ 0 := by
  intro i
  rw [Pi.neg_apply]
  rcases eq_or_ne i j with rfl | h
  · simp
  · rw [Pi.single_eq_of_ne h]; simp

theorem negUnipotent_eq_sup (j : Fin (Tag.rank .G2)) :
    negUnipotent (twistedDatum σ) =
      negUnipotentExcept (twistedDatum σ) j ⊔ (twistedDatum σ).rootGroup (-Pi.single j 1) := by
  set Φ := RootSystem.ofCartan (twistedDatum σ).isFiniteType (twistedDatum σ).divisible with hΦ
  have hneg : (-Pi.single j 1 : Fin (Tag.rank .G2) → ℤ) ∈ (twistedDatum σ).roots :=
    Φ.neg_mem _ (Φ.single_mem j)
  apply le_antisymm
  · refine iSup₂_le fun γ hγ => ?_
    by_cases h1 : γ = -Pi.single j 1
    · subst h1
      exact le_sup_right
    by_cases h2 : γ = -(2 • Pi.single j 1)
    · exfalso
      have hr : IsRoot .G2 γ := by
        have := hγ.1
        rwa [twistedDatum_roots] at this
      refine two_smul_not_root j ?_
      have e : (-γ : Fin (Tag.rank .G2) → ℤ) = 2 • Pi.single j 1 := by
        rw [h2]; funext i; simp
      exact e ▸ IsRoot.neg hr
    · refine le_sup_of_le_left (le_iSup₂_of_le (f := fun γ (_ : γ ∈ Φ.negExcept j) =>
        (twistedDatum σ).rootGroup γ) γ ⟨hγ, ?_⟩ le_rfl)
      rintro (h | h)
      · exact h1 h
      · exact h2 h
  · refine sup_le (iSup₂_le fun γ hγ => ?_) ?_
    · exact le_iSup₂_of_le (f := fun γ (_ : γ ∈ {γ | γ ∈ (twistedDatum σ).roots ∧ ht γ < 0}) =>
        (twistedDatum σ).rootGroup γ) γ hγ.1 le_rfl
    · refine le_iSup₂_of_le (f := fun γ (_ : γ ∈ {γ | γ ∈ (twistedDatum σ).roots ∧ ht γ < 0}) =>
        (twistedDatum σ).rootGroup γ) (-Pi.single j 1) ⟨hneg, ?_⟩ le_rfl
      exact ht_neg_of_nonpos (D := twistedDatum σ) hneg (neg_single_nonpos j)

theorem rootGroup_neg_single_le_normalizer (hext : SteinbergExtras (twistedDatum σ) (nHat σ) (hHat σ))
    (j : Fin (Tag.rank .G2)) :
    (twistedDatum σ).rootGroup (-Pi.single j 1) ≤
      Subgroup.normalizer (negUnipotentExcept (twistedDatum σ) j : Set (twistedGroup σ)) := by
  set Φ := RootSystem.ofCartan (twistedDatum σ).isFiniteType (twistedDatum σ).divisible with hΦ
  have hneg : (-Pi.single j 1 : Fin (Tag.rank .G2) → ℤ) ∈ (twistedDatum σ).roots :=
    Φ.neg_mem _ (Φ.single_mem j)
  refine le_normalizer_iSup₂ fun x hx γ hγ y hy => ?_
  have hc := hext.commutator_mem _ hneg γ hγ.1.1
    (Φ.linIndepPair_of_mem_negExcept (Or.inr rfl) hγ) x hx y hy
  have hle : ⨆ ε ∈ openCone (twistedDatum σ).roots (-Pi.single j 1) γ,
      (twistedDatum σ).rootGroup ε ≤ negUnipotentExcept (twistedDatum σ) j :=
    iSup₂_le fun ε hε => le_iSup₂_of_le (f := fun γ (_ : γ ∈ Φ.negExcept j) =>
      (twistedDatum σ).rootGroup γ) ε (Φ.openCone_subset_negExcept (Or.inr rfl) hγ hε) le_rfl
  have h : ⁅x, y⁆ * y ∈ negUnipotentExcept (twistedDatum σ) j :=
    mul_mem (hle hc) (le_iSup₂_of_le (f := fun γ (_ : γ ∈ Φ.negExcept j) =>
      (twistedDatum σ).rootGroup γ) γ hγ le_rfl hy)
  rwa [commutatorElement_def, inv_mul_cancel_right] at h

include hσ in
theorem root_neg_single_eq (j : Fin (Tag.rank .G2)) {u : twistedGroup σ}
    (hu : u ∈ twistedRootGroup σ (-Pi.single j 1)) : ∃ b : Apar σ j, u = yy hσ j b := by
  match j with
  | ⟨0, _⟩ =>
    obtain ⟨c, hc, huc⟩ := (mem_twistedRootSubgroupD4_iff_of_fixed hσ (isRoot_neg_single d4 (nd 2))
      proj_neg_single_two rho_neg_single_two (u : adjointGroup d4 K)).1
      ((mem_twistedRootGroup σ).1 hu)
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    change (u : adjointGroup d4 K) = (slLong σ hσ (vSL _) : adjointGroup d4 K)
    rw [slLong_val]
    exact huc.trans (slLongE_lower σ ⟨c, hc⟩).symm
  | ⟨1, _⟩ =>
    obtain ⟨c, hc⟩ := (mem_twistedRootSubgroupD4_iff_of_orbit hσ (isRoot_neg_single d4 (nd 0))
      proj_neg_single_zero rho_neg_single_zero_ne (u : adjointGroup d4 K)).1
      ((mem_twistedRootGroup σ).1 hu)
    refine ⟨c, Subtype.ext ?_⟩
    change (u : adjointGroup d4 K) = (slShort σ hσ (vSL _) : adjointGroup d4 K)
    rw [hc, xOrbit_neg_single]
    exact (slShort_lower hσ c).symm

include hσ in
theorem neg_decomp (j) {V : twistedGroup σ} (hV : V ∈ Neg (σ := σ)) :
    ∃ c : Apar σ j, ∃ n ∈ NegRad j, V = yy hσ j c * n := by
  have hext := twistedDatum_steinbergExtras σ hσ
  have h : V⁻¹ ∈ (negUnipotent (twistedDatum σ) : Subgroup (twistedGroup σ)) := inv_mem hV
  rw [negUnipotent_eq_sup j, ← SetLike.mem_coe,
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ (rootGroup_neg_single_le_normalizer hext j),
    Set.mem_mul] at h
  obtain ⟨q, hq, x, hx, hqx⟩ := h
  obtain ⟨c, rfl⟩ := root_neg_single_eq hσ j hx
  refine ⟨-c, q⁻¹, by rw [negrad_eq]; exact inv_mem hq, ?_⟩
  have h1 : yy hσ j (-c) = (yy hσ j c)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← yy_add, neg_add_cancel, yy_zero]
  rw [h1, ← mul_inv_rev, hqx, inv_inv]

end CFSG.LeanEval.Ore.TrialityD4Core.FieldsB
