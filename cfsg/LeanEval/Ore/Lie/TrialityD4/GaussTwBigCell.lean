module

public import LeanEval.Ore.Lie.TrialityD4.Inst
public import LeanEval.Ore.Lie.TrialityD4.FieldsA
public import LeanEval.Ore.Lie.GaussAbstract.BigCell

/-!
# ³D₄ item I3(A): the big cell

Every element of `twistedGroup σ` has a conjugate in `U⁻ · T · U⁺`, from the abstract
`GaussCore.bigcell_conj`.  Inputs: `Tor` normalizes `Pos`; `Pos` and the `yy j c` generate the group
(via `closure(borel ∪ N) = ⊤` and `rankOne j ≤ ⟨X_j, yy j ·⟩`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open scoped Pointwise

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.CurtisTits
  CFSG.LieType.RootSystem

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

theorem yy_surj (j : Fin (Tag.rank .G2)) {g : twistedGroup σ}
    (hg : g ∈ twistedRootGroup σ (-Pi.single j 1)) : ∃ c : Apar σ j, yy hσ j c = g := by
  rw [mem_twistedRootGroup] at hg
  match j, hg with
  | ⟨0, _⟩, hg =>
    obtain ⟨c, hc, hgc⟩ := (mem_twistedRootSubgroupD4_iff_of_fixed hσ (isRoot_neg_single d4 (nd 2))
      proj_neg_single_two rho_neg_single_two _).1 hg
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    change ((slLong σ hσ (sl2Lower (⟨c, hc⟩ : fixedField σ)) : twistedGroup σ) : adjointGroup d4 K) = _
    rw [slLong_val, slLongE_lower]
    exact hgc.symm
  | ⟨1, _⟩, hg =>
    obtain ⟨c, hgc⟩ := (mem_twistedRootSubgroupD4_iff_of_orbit hσ (isRoot_neg_single d4 (nd 0))
      proj_neg_single_zero rho_neg_single_zero_ne _).1 hg
    refine ⟨c, Subtype.ext ?_⟩
    change ((slShort σ hσ (sl2Lower c) : twistedGroup σ) : adjointGroup d4 K) = _
    rw [slShort_lower, hgc, xOrbit_neg_single]

theorem rankOne_le_closure (j : Fin (Tag.rank .G2)) :
    rankOne (twistedRootGroup σ) j ≤ Subgroup.closure ((Pos (σ := σ) : Set (twistedGroup σ)) ∪
      Set.range (fun p : Σ j, Apar σ j => yy hσ p.1 p.2)) := by
  refine sup_le (fun x hx => Subgroup.subset_closure (Or.inl ?_)) (fun x hx => ?_)
  · exact A.root_le_pos (A.single_isRoot j) (by rw [A.single_ht]; exact one_pos) hx
  · obtain ⟨c, rfl⟩ := yy_surj hσ j hx
    exact Subgroup.subset_closure (Or.inr ⟨⟨j, c⟩, rfl⟩)

theorem d4t_hgen : Subgroup.closure ((Pos (σ := σ) : Set (twistedGroup σ)) ∪
      Set.range (fun p : Σ j, Apar σ j => yy hσ p.1 p.2)) = ⊤ := by
  set C := Subgroup.closure ((Pos (σ := σ) : Set (twistedGroup σ)) ∪
      Set.range (fun p : Σ j, Apar σ j => yy hσ p.1 p.2)) with hC
  have hct := twistedDatum_isCTGroupDatum σ hσ
  rw [eq_top_iff, ← closure_borel_union_range hct, Subgroup.closure_le]
  rintro x (hx | ⟨i, rfl⟩)
  · have hx' : x ∈ (borel (twistedDatum σ) (hHat σ) : Subgroup (twistedGroup σ)) := hx
    obtain ⟨t, ht, u, hu, rfl⟩ : ∃ t ∈ (⨆ k, hHat σ k : Subgroup (twistedGroup σ)), ∃ u ∈ Pos (σ := σ),
        x = t * u := by
      have this : x ∈ (borel (twistedDatum σ) (hHat σ) : Set (twistedGroup σ)) := hx'
      rw [coe_borel hct] at this
      obtain ⟨t, ht, u, hu, e⟩ := Set.mem_mul.1 this
      exact ⟨t, ht, u, hu, e.symm⟩
    refine mul_mem ?_ (Subgroup.subset_closure (Or.inl hu))
    have hle : (⨆ k, hHat σ k : Subgroup (twistedGroup σ)) ≤ C :=
      iSup_le fun k => (hHat_le_rankOne hσ k).trans (rankOne_le_closure hσ k)
    exact hle ht
  · exact rankOne_le_closure hσ i (nHat_mem_rankOne σ i)

theorem d4t_hTP : ∀ t ∈ Tor hσ, ∀ u ∈ Pos (σ := σ), t * u * t⁻¹ ∈ Pos (σ := σ) := by
  intro t ht u hu
  have hct := twistedDatum_isCTGroupDatum σ hσ
  have h1 : t ∈ borel (twistedDatum σ) (hHat σ) :=
    iSup_le_borel (A.tor_le_hHat hσ ht)
  have h2 := borel_le_normalizer_posUnipotent hct h1
  exact (Subgroup.mem_normalizer_iff.1 h2 u).1 hu

theorem card_ge_three (hq : 4 ≤ Nat.card (fixedField σ)) (j : Fin (Tag.rank .G2)) :
    3 ≤ Nat.card (Apar σ j) := by
  match j with
  | ⟨0, _⟩ => exact le_trans (by norm_num) hq
  | ⟨1, _⟩ =>
    have : Nat.card (fixedField σ) ≤ Nat.card K :=
      Nat.card_le_card_of_injective (fun x : fixedField σ => (x : K)) Subtype.val_injective
    exact le_trans (by norm_num) (le_trans hq this)

/-- **Item I3(A).**  Every element is conjugate into `U⁻ · T · U⁺`. -/
theorem d4t_bigcell (hq : 4 ≤ Nat.card (fixedField σ)) (g : twistedGroup σ) :
    ∃ kk : twistedGroup σ, ∃ V T U : twistedGroup σ,
      kk * g * kk⁻¹ = V * T * U ∧ V ∈ Neg ∧ T ∈ Tor hσ ∧ U ∈ Pos := by
  haveI : ∀ j, Finite (Apar σ j) := instFiniteApar σ
  exact GaussCore.bigcell_conj (D := d4tCore hσ (fun _ _ => 0)) (card_ge_three hq)
    (d4t_hTP hσ) (d4t_hgen hσ) g

end CFSG.LeanEval.Ore.TrialityD4Core
