module

public import LeanEval.Ore.Lie.TrialityD4.Core
public import LeanEval.Ore.Lie.F4.Instance
public import LeanEval.Ore.Lie.F4.AdjointRegular
public import CFSG.LieType.Steinberg.TwistedD4.Bruhat
public import CFSG.ClassicalInvolution.Balance.LayerGenerationShortAdjoint

/-!
# ³D₄: a regular torus element of the Steinberg twisted group (item I4)

`h0 = h_{α₂}(s^5) · h_{short}(s^3)` with `s ∈ F_q^×` of order `> 10` is the `ρ^∨`-type torus element
`∏ torusElt i (s^{c i})`, `c = (3,3,5,3)`; it acts on the adjoint module by `s^{height}`.  It lies in
the twisted group, normalises `Pos`/`Neg` (root groups are permuted by `hHat`), and has trivial
centraliser in `Pos`, `Neg` by the F4 matrix argument (`F4/Centraliser`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.Steinberg.Adjoint CFSG.LeanEval.Ore.Chev

@[expose] def d4c : Fin Tag.D4.rank → ℤ := ![3, 3, 5, 3]

theorem d4_cartan_col : ∀ j, ∑ i, d4c i * Tag.D4.cartan i j = 1 := by
  intro j; revert j; decide +kernel

theorem d4_heightBound' : HeightBound Tag.D4 5 := by
  refine ⟨by norm_num, fun α hα => ?_⟩
  have h : α ∈ rootFinset Tag.D4 := mem_rootFinset.2 hα
  have key : ∀ α ∈ rootFinset Tag.D4, |height (τ := Tag.D4) α| ≤ 5 := by decide +kernel
  exact key α h

theorem d4_heightBound : HeightBound d4 5 := d4_heightBound'

variable {K : Type} [Field K] {σ : K →+* K}

theorem pinnedX_mem_posU {γ : Fin d4.rank → ℤ} (hγ : IsRoot d4 γ) (hpos : 0 < height γ) (c : K) :
    pinnedX d4 K γ c ∈ posFiltration (posU d4 5) 1 := by
  refine posUnipotent_le_posU d4_heightBound ?_
  exact Subgroup.mem_iSup_of_mem γ (Subgroup.mem_iSup_of_mem ⟨hγ, hpos⟩
    (Subgroup.subset_closure ⟨c, rfl⟩))

theorem pinnedX_mem_posV {γ : Fin d4.rank → ℤ} (hγ : IsRoot d4 γ) (hneg : height γ < 0) (c : K) :
    pinnedX d4 K γ c ∈ posFiltration (posV d4 5) 1 := by
  refine negUnipotent_le_posV d4_heightBound ?_
  exact Subgroup.mem_iSup_of_mem γ (Subgroup.mem_iSup_of_mem ⟨hγ, hneg⟩
    (Subgroup.subset_closure ⟨c, rfl⟩))

theorem coe_mem_of_mem_rootGroup {γ : Fin d4.rank → ℤ} (hγ : IsRoot d4 γ)
    {y : adjointGroup d4 K} (hy : y ∈ rootGroup (rootOperatorFamily d4) K γ) :
    ∃ c : K, (y : ModGL d4 K) = pinnedX d4 K γ c := by
  unfold rootGroup at hy
  rw [dif_pos hγ] at hy
  obtain ⟨c, hc⟩ := (rootOperatorFamily d4).mem_rootSubgroup.1 hy
  refine ⟨(((rootOperatorFamily d4).pinnedFamilySign γ : ℤ) : K) * c, ?_⟩
  have := CFSG.ClassicalInvolution.Balance.coe_xPar_eq_pinnedX (K := K) hγ c
  rw [xPar_of_isRoot hγ] at this
  rw [← hc]
  exact this

theorem pos_coe_mem {p : twistedGroup σ} (hp : p ∈ Pos (σ := σ)) :
    ((p : adjointGroup d4 K) : ModGL d4 K) ∈ posFiltration (posU d4 5) 1 := by
  have hp' : p ∈ CFSG.LieType.Steinberg.posUnipotent (twistedDatum σ) := hp
  unfold CFSG.LieType.Steinberg.posUnipotent at hp'
  rw [twisted_setOf_pos_eq] at hp'
  have h := iSup_twistedRootGroup_le σ (fun h => 0 < h) hp'
  rw [Subgroup.mem_comap] at h
  have key : (⨆ γ ∈ {γ : Fin d4.rank → ℤ | IsRoot d4 γ ∧ 0 < ht γ},
      rootGroup (rootOperatorFamily d4) K γ) ≤
      (posFiltration (posU d4 5) 1).comap (adjointGroup d4 K).subtype := by
    refine iSup₂_le fun γ hγ y hy => ?_
    obtain ⟨c, hc⟩ := coe_mem_of_mem_rootGroup hγ.1 hy
    rw [Subgroup.mem_comap, Subgroup.coe_subtype, hc]
    exact pinnedX_mem_posU hγ.1 hγ.2 c
  exact key h

theorem neg_coe_mem {p : twistedGroup σ} (hp : p ∈ Neg (σ := σ)) :
    ((p : adjointGroup d4 K) : ModGL d4 K) ∈ posFiltration (posV d4 5) 1 := by
  have hp' : p ∈ CFSG.LieType.Steinberg.negUnipotent (twistedDatum σ) := hp
  unfold CFSG.LieType.Steinberg.negUnipotent at hp'
  rw [twisted_setOf_neg_eq] at hp'
  have h := iSup_twistedRootGroup_le σ (fun h => h < 0) hp'
  rw [Subgroup.mem_comap] at h
  have key : (⨆ γ ∈ {γ : Fin d4.rank → ℤ | IsRoot d4 γ ∧ ht γ < 0},
      rootGroup (rootOperatorFamily d4) K γ) ≤
      (posFiltration (posV d4 5) 1).comap (adjointGroup d4 K).subtype := by
    refine iSup₂_le fun γ hγ y hy => ?_
    obtain ⟨c, hc⟩ := coe_mem_of_mem_rootGroup hγ.1 hy
    rw [Subgroup.mem_comap, Subgroup.coe_subtype, hc]
    exact pinnedX_mem_posV hγ.1 hγ.2 c
  exact key h

section Torus

variable [Finite K]

/-- `s ∈ F_q^×` seen in `K^×`. -/
@[expose] def sK (s : (fixedField σ)ˣ) : Kˣ := Units.map (fixedField σ).subtype.toMonoidHom s

theorem map_sigma_sK (s : (fixedField σ)ˣ) : Units.map σ.toMonoidHom (sK s) = sK s :=
  Units.ext s.1.2

theorem map_sigma_sK_pow (s : (fixedField σ)ˣ) (n : ℕ) :
    Units.map σ.toMonoidHom (sK s ^ n) = sK s ^ n := by
  rw [map_pow, map_sigma_sK]

theorem sK_pow_mem_fixedUnits (s : (fixedField σ)ˣ) (n : ℕ) : sK s ^ n ∈ fixedUnits σ := by
  rw [mem_fixedUnits]
  exact congrArg Units.val (map_sigma_sK_pow s n)

/-- the regular torus element, in the adjoint group. -/
@[expose] def h0E (s : (fixedField σ)ˣ) : adjointGroup d4 K :=
  torusElement d4 K (nd 2) (sK s ^ 5) *
    (torusElement d4 K (nd 0) (sK s ^ 3) * torusElement d4 K (nd 1) (sK s ^ 3) *
      torusElement d4 K (nd 3) (sK s ^ 3))

theorem h0E_eq (s : (fixedField σ)ˣ) :
    h0E s = hLongHom σ ⟨sK s ^ 5, sK_pow_mem_fixedUnits s 5⟩ * hShortHom σ (sK s ^ 3) := by
  rw [hShortHom_apply, map_sigma_sK_pow, map_sigma_sK_pow]
  rfl

theorem hLong_mem (hσ : ∀ c, σ (σ (σ c)) = c) (s : (fixedField σ)ˣ) :
    hLongHom σ ⟨sK s ^ 5, sK_pow_mem_fixedUnits s 5⟩ ∈ twistedGroup σ :=
  hHatE_le_twistedGroup hσ ⟨0, by decide⟩ (show _ ∈ (hLongHom σ).range from ⟨_, rfl⟩)

theorem hShort_mem (hσ : ∀ c, σ (σ (σ c)) = c) (s : (fixedField σ)ˣ) :
    hShortHom σ (sK s ^ 3) ∈ twistedGroup σ :=
  hHatE_le_twistedGroup hσ ⟨1, by decide⟩ (show _ ∈ (hShortHom σ).range from ⟨_, rfl⟩)

/-- the two torus factors as elements of the twisted group, in `hHat 0`, `hHat 1`. -/
@[expose] def h0a (hσ : ∀ c, σ (σ (σ c)) = c) (s : (fixedField σ)ˣ) : twistedGroup σ :=
  ⟨_, hLong_mem hσ s⟩
@[expose] def h0b (hσ : ∀ c, σ (σ (σ c)) = c) (s : (fixedField σ)ˣ) : twistedGroup σ :=
  ⟨_, hShort_mem hσ s⟩

theorem h0a_mem (hσ : ∀ c, σ (σ (σ c)) = c) (s : (fixedField σ)ˣ) :
    h0a hσ s ∈ hHat σ ⟨0, by decide⟩ :=
  (Subgroup.mem_subgroupOf).2 (show _ ∈ (hLongHom σ).range from ⟨_, rfl⟩)

theorem h0b_mem (hσ : ∀ c, σ (σ (σ c)) = c) (s : (fixedField σ)ˣ) :
    h0b hσ s ∈ hHat σ ⟨1, by decide⟩ :=
  (Subgroup.mem_subgroupOf).2 (show _ ∈ (hShortHom σ).range from ⟨_, rfl⟩)

/-- the regular torus element of the twisted group -/
@[expose] def h0 (hσ : ∀ c, σ (σ (σ c)) = c) (s : (fixedField σ)ˣ) : twistedGroup σ :=
  h0a hσ s * h0b hσ s

theorem coe_h0E (s : (fixedField σ)ˣ) :
    ((h0E s : adjointGroup d4 K) : ModGL d4 K) = torusProd d4 K (regList d4 K d4c (sK s)) := by
  have hc : ∀ (a b : Fin d4.rank) (t u : Kˣ),
      torusElt d4 K a t * torusElt d4 K b u = torusElt d4 K b u * torusElt d4 K a t :=
    fun a b t u => congrArg Subtype.val (torusElement_commute (τ := d4) (K := K) a b t u).eq
  have hl : regList d4 K d4c (sK s) = [(nd 0, sK s ^ (3 : ℤ)), (nd 1, sK s ^ (3 : ℤ)),
      (nd 2, sK s ^ (5 : ℤ)), (nd 3, sK s ^ (3 : ℤ))] := by
    unfold regList; rfl
  rw [hl]
  simp only [torusProd_cons, torusProd_nil, mul_one, zpow_ofNat]
  change torusElt d4 K (nd 2) (sK s ^ 5) *
    (torusElt d4 K (nd 0) (sK s ^ 3) * torusElt d4 K (nd 1) (sK s ^ 3) *
      torusElt d4 K (nd 3) (sK s ^ 3)) = _
  have e02 := hc (nd 2) (nd 0) (sK s ^ 5) (sK s ^ 3)
  have e12 := hc (nd 2) (nd 1) (sK s ^ 5) (sK s ^ 3)
  calc _ = (torusElt d4 K (nd 2) (sK s ^ 5) * torusElt d4 K (nd 0) (sK s ^ 3)) *
        torusElt d4 K (nd 1) (sK s ^ 3) * torusElt d4 K (nd 3) (sK s ^ 3) := by group
    _ = torusElt d4 K (nd 0) (sK s ^ 3) * (torusElt d4 K (nd 2) (sK s ^ 5) *
        torusElt d4 K (nd 1) (sK s ^ 3)) * torusElt d4 K (nd 3) (sK s ^ 3) := by rw [e02]; group
    _ = _ := by rw [e12]; group

theorem coe_h0 (hσ : ∀ c, σ (σ (σ c)) = c) (s : (fixedField σ)ˣ) :
    (((h0 hσ s : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) =
      torusProd d4 K (regList d4 K d4c (sK s)) := by
  rw [← coe_h0E]
  exact congrArg Subtype.val (h0E_eq s).symm

/-- elements of `hHat` normalise `Pos` -/
theorem hHat_conj_pos (hσ : ∀ c, σ (σ (σ c)) = c) (l : Fin (Tag.rank .G2)) {h : twistedGroup σ}
    (hh : h ∈ hHat σ l) {p : twistedGroup σ} (hp : p ∈ Pos (σ := σ)) : h * p * h⁻¹ ∈ Pos (σ := σ) := by
  have hle : Pos (σ := σ) ≤ (Pos (σ := σ)).comap (MulAut.conj h).toMonoidHom := by
    refine iSup₂_le fun β hβ x hx => ?_
    rw [Subgroup.mem_comap]
    have hr := isRoot_of_mem_twistedDatum_roots σ hβ.1
    have hx' : x ∈ twistedRootGroup σ β := hx
    have := hHat_conj_mem σ l hr hh hx'
    exact Subgroup.mem_iSup_of_mem β (Subgroup.mem_iSup_of_mem hβ this)
  exact hle hp

theorem hHat_conj_neg (hσ : ∀ c, σ (σ (σ c)) = c) (l : Fin (Tag.rank .G2)) {h : twistedGroup σ}
    (hh : h ∈ hHat σ l) {p : twistedGroup σ} (hp : p ∈ Neg (σ := σ)) : h * p * h⁻¹ ∈ Neg (σ := σ) := by
  have hle : Neg (σ := σ) ≤ (Neg (σ := σ)).comap (MulAut.conj h).toMonoidHom := by
    refine iSup₂_le fun β hβ x hx => ?_
    rw [Subgroup.mem_comap]
    have hr := isRoot_of_mem_twistedDatum_roots σ hβ.1
    have hx' : x ∈ twistedRootGroup σ β := hx
    have := hHat_conj_mem σ l hr hh hx'
    exact Subgroup.mem_iSup_of_mem β (Subgroup.mem_iSup_of_mem hβ this)
  exact hle hp

theorem h0_norm_pos (hσ : ∀ c, σ (σ (σ c)) = c) (s : (fixedField σ)ˣ) {p : twistedGroup σ}
    (hp : p ∈ Pos (σ := σ)) : h0 hσ s * p * (h0 hσ s)⁻¹ ∈ Pos (σ := σ) := by
  have := hHat_conj_pos hσ _ (h0a_mem hσ s) (hHat_conj_pos hσ _ (h0b_mem hσ s) hp)
  simpa [h0, mul_assoc] using this

theorem h0_norm_neg (hσ : ∀ c, σ (σ (σ c)) = c) (s : (fixedField σ)ˣ) {p : twistedGroup σ}
    (hp : p ∈ Neg (σ := σ)) : h0 hσ s * p * (h0 hσ s)⁻¹ ∈ Neg (σ := σ) := by
  have := hHat_conj_neg hσ _ (h0a_mem hσ s) (hHat_conj_neg hσ _ (h0b_mem hσ s) hp)
  simpa [h0, mul_assoc] using this

/-- `s ∈ F_q^×` has no small power equal to `1`: transport to `K^×`. -/
theorem sK_pow_ne_one {s : (fixedField σ)ˣ} (hs : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → s ^ k ≠ 1) :
    ∀ k : ℕ, 1 ≤ k → (k : ℤ) ≤ 2 * 5 * 1 → sK s ^ k ≠ 1 := by
  intro k hk1 hk2 h
  refine hs k hk1 (by omega) ?_
  apply Units.map_injective (f := (fixedField σ).subtype.toMonoidHom) (Subfield.subtype_injective _)
  rw [map_pow, map_one]
  exact h

theorem h0_cent_pos (hσ : ∀ c, σ (σ (σ c)) = c) {s : (fixedField σ)ˣ}
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → s ^ k ≠ 1) {p : twistedGroup σ} (hp : p ∈ Pos (σ := σ))
    (hcomm : h0 hσ s * p = p * h0 hσ s) : p = 1 := by
  have hu := pos_coe_mem hp
  have hc : (torusProd d4 K (regList d4 K d4c (sK s)) : Module.End K (RootModule d4 K)) *
      ((p : adjointGroup d4 K) : ModGL d4 K) =
      ((p : adjointGroup d4 K) : ModGL d4 K) * torusProd d4 K (regList d4 K d4c (sK s)) := by
    rw [← coe_h0 hσ s]
    have := congrArg (fun g : twistedGroup σ =>
      (((g : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K))) hcomm
    simpa using this
  have h1 := eq_one_of_commute (regList d4 K d4c (sK s)) (posU d4 5) ?_ hu hc
  · exact Subtype.ext (Subtype.ext h1)
  · intro a b hab
    have h1 := abs_le.1 (d4_heightBound.abs_weight a)
    have h2 := abs_le.1 (d4_heightBound.abs_weight b)
    unfold posU at hab
    refine char_ne d4_heightBound d4c 1 one_pos d4_cartan_col (sK s) (sK_pow_ne_one hs) a b
      (by omega) ?_
    rw [abs_le]; constructor <;> omega

theorem h0_cent_neg (hσ : ∀ c, σ (σ (σ c)) = c) {s : (fixedField σ)ˣ}
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → s ^ k ≠ 1) {p : twistedGroup σ} (hp : p ∈ Neg (σ := σ))
    (hcomm : h0 hσ s * p = p * h0 hσ s) : p = 1 := by
  have hu := neg_coe_mem hp
  have hc : (torusProd d4 K (regList d4 K d4c (sK s)) : Module.End K (RootModule d4 K)) *
      ((p : adjointGroup d4 K) : ModGL d4 K) =
      ((p : adjointGroup d4 K) : ModGL d4 K) * torusProd d4 K (regList d4 K d4c (sK s)) := by
    rw [← coe_h0 hσ s]
    have := congrArg (fun g : twistedGroup σ =>
      (((g : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K))) hcomm
    simpa using this
  have h1 := eq_one_of_commute (regList d4 K d4c (sK s)) (posV d4 5) ?_ hu hc
  · exact Subtype.ext (Subtype.ext h1)
  · intro a b hab
    have h1 := abs_le.1 (d4_heightBound.abs_weight a)
    have h2 := abs_le.1 (d4_heightBound.abs_weight b)
    unfold posV at hab
    refine char_ne d4_heightBound d4c 1 one_pos d4_cartan_col (sK s) (sK_pow_ne_one hs) a b
      (by omega) ?_
    rw [abs_le]; constructor <;> omega

/-- **I4 (Steinberg model).**  For `|F_q| ≥ 12` there is `h ∈ twistedGroup σ` normalising `Pos` and
`Neg` and with trivial centraliser in each. -/
theorem exists_regular_tw (hσ : ∀ c, σ (σ (σ c)) = c) (hq : 12 ≤ Nat.card (fixedField σ)) :
    ∃ h : twistedGroup σ,
      (∀ p ∈ Pos (σ := σ), h * p * h⁻¹ ∈ Pos (σ := σ)) ∧
      (∀ p ∈ Pos (σ := σ), h * p = p * h → p = 1) ∧
      (∀ p ∈ Neg (σ := σ), h * p * h⁻¹ ∈ Neg (σ := σ)) ∧
      (∀ p ∈ Neg (σ := σ), h * p = p * h → p = 1) := by
  have : Finite (fixedField σ) := inferInstance
  obtain ⟨s, hs⟩ := exists_regular_unit (fixedField σ) 10 (by omega)
  exact ⟨h0 hσ s, fun p hp => h0_norm_pos hσ s hp, fun p hp => h0_cent_pos hσ hs hp,
    fun p hp => h0_norm_neg hσ s hp, fun p hp => h0_cent_neg hσ hs hp⟩

end Torus

end CFSG.LeanEval.Ore.TrialityD4Core
