module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePDecomp

/-!
# ²E₆ route P for an arbitrary removed relative node `i` (generalisation of `RoutePDefs/Filt/Decomp`)

`wtN i β = β i`; `RadN i m = RFil (twistedDatum k θ) (wtN i) m` (root groups of weight `≥ m`),
`NegRadN`, `LeviN` (weight-`0` root groups and the torus), `PosLN`, `NegLN`.  Levels of an `F₄`
root at node `i` lie in `[-Lmax i, Lmax i]`, `Lmax = (2,3,4,2)` (the highest root).
The node-1 objects `RadP`, `NegRadP`, `LeviP`, `PosL`, `NegL` are the special case `i = 1`
(`RadP_eq_RadN` etc.).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Universal CFSG.LieType.CurtisTits
  CFSG.LieType.RootSystem CFSG.LeanEval.Ore.TrialityD4Core
open scoped commutatorElement

variable {k : Type} [Field k] {θ : k →+* k}

/-- maximal level of an `F₄` root at node `i` (coefficients of the highest root `(2,3,4,2)`) -/
@[expose] def Lmax (i : Fin (Tag.rank .F4)) : ℕ := (![2, 3, 4, 2] : Fin (Tag.rank .F4) → ℕ) i

/-- the weight "coefficient of the relative node `i`" -/
@[expose] def wtN (i : Fin (Tag.rank .F4)) : (Fin (Tag.rank .F4) → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ => ℤ) i

/-- central filtration of a radical `R` by levels `1 … L`, stable under the Levi `Lv` -/
structure RadFiltN (L : ℕ) (R Lv : Subgroup (fixedGroup k θ)) where
  F : ℕ → Subgroup (fixedGroup k θ)
  first : F 1 = R
  last : F (L + 1) = ⊥
  anti : ∀ m, F (m + 1) ≤ F m
  comm : ∀ m l, 1 ≤ m → 1 ≤ l → ∀ x ∈ F m, ∀ y ∈ F l, x * y * x⁻¹ * y⁻¹ ∈ F (m + l)
  norm : ∀ m, 1 ≤ m → Lv ≤ Subgroup.normalizer (F m : Set (fixedGroup k θ))

variable (k θ)

abbrev RadN (i : Fin (Tag.rank .F4)) (m : ℤ) : Subgroup (fixedGroup k θ) :=
  Datum.RFil (twistedDatum k θ) (wtN i) m

abbrev NegRadN (i : Fin (Tag.rank .F4)) (m : ℤ) : Subgroup (fixedGroup k θ) :=
  Datum.RFil (twistedDatum k θ) (-wtN i) m

/-- Levi of the maximal parabolic obtained by removing the relative node `i`. -/
@[expose] def LeviN (i : Fin (Tag.rank .F4)) (hθ : ∀ c, θ (θ c) = c) : Subgroup (fixedGroup k θ) :=
  (⨆ β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0}, twistedRootGroup k θ β) ⊔
    ⨆ j, hHat k θ j

@[expose] def PosLN (i : Fin (Tag.rank .F4)) : Subgroup (fixedGroup k θ) :=
  ⨆ β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0 ∧ 0 < ht β}, twistedRootGroup k θ β

@[expose] def NegLN (i : Fin (Tag.rank .F4)) : Subgroup (fixedGroup k θ) :=
  ⨆ β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0 ∧ ht β < 0}, twistedRootGroup k θ β

variable {k θ}

/-- levels of `F₄` roots at node `i` lie in `[-Lmax i, Lmax i]` -/
theorem f4_lvl_bound_N (i : Fin (Tag.rank .F4)) :
    ∀ β, IsRoot .F4 β → -(Lmax i : ℤ) ≤ β i ∧ β i ≤ Lmax i := by
  rw [forall_f4]
  revert i
  decide +kernel

theorem wtN_apply (i : Fin (Tag.rank .F4)) (β : Fin (twistedDatum k θ).rank → ℤ) :
    wtN i β = β i := rfl

variable (hθ : ∀ c, θ (θ c) = c)

include hθ in
/-- weight filtration for a weight `w` with levels `≤ L` is a `RadFiltN`, stable under the Levi. -/
theorem radFilt_gen_N (i : Fin (Tag.rank .F4)) (L : ℕ)
    (w : (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ)
    (hbound : ∀ β ∈ (twistedDatum k θ).roots, w β ≤ L)
    (hw0 : ∀ β, w β = 0 ↔ wtN i β = 0) :
    ∃ h : RadFiltN L (Datum.RFil (twistedDatum k θ) w 1) (LeviN k θ i hθ),
      ∀ m : ℕ, h.F m = Datum.RFil (twistedDatum k θ) w m := by
  classical
  refine ⟨{ F := fun m => Datum.RFil (twistedDatum k θ) w m
            first := by simp
            last := ?_
            anti := fun m => Layer.Fil_mono _ _ _ (by push_cast; omega)
            comm := fun m l hm hl x hx y hy => ?_
            norm := fun m hm => ?_ }, fun m => rfl⟩
  · refine eq_bot_iff.2 (iSup₂_le fun β hβ => absurd hβ.2 (not_le.2 ?_))
    have := hbound β hβ.1
    push_cast; omega
  · have := Layer.Fil_comm_all (twistedDatum k θ).rootGroup (twistedDatum k θ).roots w
      (datum_comm_tw hθ w) (k := (m : ℤ)) (l := (l : ℤ)) (by omega) (by omega) x hx y hy
    simpa using this
  · refine sup_le ?_ ?_
    · exact Layer.Fil_normalizer_of_zero (twistedDatum k θ).rootGroup (twistedDatum k θ).roots w
        (S := {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0})
        (fun α hα => ⟨hα.1, (hw0 α).2 hα.2⟩)
        (fun δ hδ γ hγ hw x hx y hy =>
          datum_comm0_tw hθ w δ hδ.1 ((hw0 δ).2 hδ.2) γ hγ hw x hx y hy) (m := (m : ℤ)) (by omega)
    · refine CFSG.LieType.Steinberg.le_normalizer_iSup₂
        (X := twistedRootGroup k θ) (P := {β | β ∈ (twistedDatum k θ).roots ∧ (m : ℤ) ≤ w β})
        fun x hx γ hγ y hy => ?_
      exact Layer.mem_Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots w hγ.1 hγ.2
        ((Subgroup.mem_normalizer_iff.1 (CFSG.LieType.Steinberg.iSup_le_normalizer_rootGroup
          (twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)) hγ.1 hx) y).1 hy)

include hθ in
/-- **Piece A for an arbitrary removed node `i`.** -/
theorem radFilt_N (i : Fin (Tag.rank .F4)) :
    (∃ h : RadFiltN (Lmax i) (RadN k θ i 1) (LeviN k θ i hθ), ∀ m : ℕ, h.F m = RadN k θ i m) ∧
      ∃ h : RadFiltN (Lmax i) (NegRadN k θ i 1) (LeviN k θ i hθ),
        ∀ m : ℕ, h.F m = NegRadN k θ i m := by
  refine ⟨radFilt_gen_N hθ i (Lmax i) (wtN i) (fun β hβ => (f4_lvl_bound_N i β
      ((mem_roots_iff k θ).1 hβ)).2) (fun β => Iff.rfl),
    radFilt_gen_N hθ i (Lmax i) (-wtN i) (fun β hβ => ?_) (fun β => ?_)⟩
  · have := (f4_lvl_bound_N i β ((mem_roots_iff k θ).1 hβ)).1
    show -(β i) ≤ (Lmax i : ℤ)
    omega
  · show -(β i) = 0 ↔ β i = 0
    omega

/-- `Pos = PosLN · RadN i 1`. -/
theorem posDecomp_N (i : Fin (Tag.rank .F4)) (hθ : ∀ c, θ (θ c) = c) :
    ∀ U ∈ posUnipotent (twistedDatum k θ), ∃ u ∈ PosLN k θ i, ∃ y ∈ RadN k θ i 1, U = u * y := by
  obtain ⟨⟨h, hF⟩, -⟩ := radFilt_N hθ i
  have hnorm : PosLN k θ i ≤ Subgroup.normalizer (RadN k θ i 1 : Set (fixedGroup k θ)) := by
    have hle : PosLN k θ i ≤ LeviN k θ i hθ :=
      le_trans (iSup₂_le fun β hβ => le_iSup₂_of_le
        (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0}) =>
          twistedRootGroup k θ β) β ⟨hβ.1, hβ.2.1⟩ le_rfl) le_sup_left
    have := h.norm 1 le_rfl
    rw [h.first] at this
    exact hle.trans this
  have hle : posUnipotent (twistedDatum k θ) ≤ PosLN k θ i ⊔ RadN k θ i 1 := by
    refine iSup₂_le fun β hβ => ?_
    have hroot := (mem_roots_iff k θ).1 hβ.1
    have hpos : 0 < ht β := hβ.2
    have hnn := (f4_ht_pos_iff β hroot).1 hpos i
    by_cases h0 : wtN i β = 0
    · exact le_sup_of_le_left (le_iSup₂_of_le (f := fun β
        (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0 ∧ 0 < ht β}) =>
          twistedRootGroup k θ β) β ⟨hβ.1, h0, hpos⟩ le_rfl)
    · intro x hx
      refine Subgroup.mem_sup_right ?_
      exact Layer.mem_Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots (wtN i) hβ.1
        (by have : wtN i β = β i := rfl; omega) hx
  intro U hU
  exact exists_mul_of_normalizer hnorm U (hle hU)

/-- `Neg = NegRadN i 1 · NegLN`. -/
theorem negDecomp_N (i : Fin (Tag.rank .F4)) (hθ : ∀ c, θ (θ c) = c) :
    ∀ V ∈ negUnipotent (twistedDatum k θ), ∃ x ∈ NegRadN k θ i 1, ∃ v ∈ NegLN k θ i, V = x * v := by
  obtain ⟨-, ⟨h, hF⟩⟩ := radFilt_N hθ i
  have hnorm : NegLN k θ i ≤ Subgroup.normalizer (NegRadN k θ i 1 : Set (fixedGroup k θ)) := by
    have hle : NegLN k θ i ≤ LeviN k θ i hθ :=
      le_trans (iSup₂_le fun β hβ => le_iSup₂_of_le
        (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0}) =>
          twistedRootGroup k θ β) β ⟨hβ.1, hβ.2.1⟩ le_rfl) le_sup_left
    have := h.norm 1 le_rfl
    rw [h.first] at this
    exact hle.trans this
  have hle : negUnipotent (twistedDatum k θ) ≤ NegLN k θ i ⊔ NegRadN k θ i 1 := by
    refine iSup₂_le fun β hβ => ?_
    have hroot := (mem_roots_iff k θ).1 hβ.1
    have hneg : ht β < 0 := hβ.2
    have hnn := (f4_ht_neg_iff β hroot).1 hneg i
    by_cases h0 : wtN i β = 0
    · exact le_sup_of_le_left (le_iSup₂_of_le (f := fun β
        (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0 ∧ ht β < 0}) =>
          twistedRootGroup k θ β) β ⟨hβ.1, h0, hneg⟩ le_rfl)
    · intro x hx
      refine Subgroup.mem_sup_right ?_
      exact Layer.mem_Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots (-wtN i) hβ.1
        (by have : wtN i β = β i := rfl
            show 1 ≤ -(wtN i β)
            omega) hx
  intro V hV
  exact exists_mul_of_normalizer' hnorm V (hle hV)

theorem RadP_eq_RadN (m : ℤ) : RadP k θ m = RadN k θ ⟨1, by decide⟩ m := rfl
theorem NegRadP_eq_NegRadN (m : ℤ) : NegRadP k θ m = NegRadN k θ ⟨1, by decide⟩ m := rfl
theorem LeviP_eq_LeviN (hθ : ∀ c, θ (θ c) = c) : LeviP k θ hθ = LeviN k θ ⟨1, by decide⟩ hθ := rfl
theorem PosL_eq_PosLN : PosL k θ = PosLN k θ ⟨1, by decide⟩ := rfl
theorem NegL_eq_NegLN : NegL k θ = NegLN k θ ⟨1, by decide⟩ := rfl

end CFSG.LeanEval.Ore.TwistedE6Core
