module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePDefs

/-!
# ²E₆(q), twisted route P, piece A: the radical filtration (`radFilt_e6t`)

`RadP m`, `NegRadP m` for `m = 1, 2, 3` form `RadFilt`s for the radical of the maximal parabolic of
relative node 1 and its opposite; `LeviP` (weight-0 root groups and the torus) normalises each layer.
The generic commutator calculus is `Datum.datum_comm` / `Layer.Fil_comm_all`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Universal CFSG.LieType.CurtisTits
  CFSG.LieType.RootSystem CFSG.LeanEval.Ore.TrialityD4Core
open scoped commutatorElement

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- levels of `F₄` roots at node `1` lie in `[-3, 3]` -/
theorem f4_lvl_bound : ∀ β, IsRoot .F4 β → -3 ≤ β ⟨1, by decide⟩ ∧ β ⟨1, by decide⟩ ≤ 3 := by
  rw [forall_f4]; decide +kernel

/-- root groups of the twisted datum are abelian -/
theorem twisted_rootGroup_abelian {β : Fin (Tag.rank .F4) → ℤ}
    (hβ : β ∈ (twistedDatum k θ).roots) {x y : fixedGroup k θ}
    (hx : x ∈ twistedRootGroup k θ β) (hy : y ∈ twistedRootGroup k θ β) : x * y = y * x := by
  have hE := twistedDatum_rootGroupCommutators (k := k) θ
  have h' : ⁅x, y⁆ ∈ ⁅(twistedDatum k θ).rootGroup β, (twistedDatum k θ).rootGroup β⁆ :=
    Subgroup.commutator_mem_commutator hx hy
  rw [hE.commutator_eq_bot β hβ (CFSG.LieType.TitsSimplicity.two_smul_notMem_roots rfl hβ), Subgroup.mem_bot] at h'
  exact (commutatorElement_eq_one_iff_commute.1 h').eq

variable (k θ) in
/-- the datum's roots -/
theorem mem_roots_iff {β : Fin (Tag.rank .F4) → ℤ} :
    β ∈ (twistedDatum k θ).roots ↔ IsRoot .F4 β := by
  rw [twistedDatum_roots]; rfl

include hθ in
theorem datum_comm_tw (w : (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ) :
    ∀ α ∈ (twistedDatum k θ).roots, ∀ γ ∈ (twistedDatum k θ).roots, 1 ≤ w α → 1 ≤ w γ →
      ∀ x ∈ twistedRootGroup k θ α, ∀ y ∈ twistedRootGroup k θ γ,
        x * y * x⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) w (w α + w γ) :=
  Datum.datum_comm (twistedDatum k θ) w (twistedDatum_steinbergExtras θ hθ).commutator_mem
    (Datum.hpar_of_reduced (twistedDatum k θ) w rfl fun β hβ x hx y hy =>
      twisted_rootGroup_abelian hβ hx hy)

include hθ in
/-- a weight-`0` root group normalises the layers -/
theorem datum_comm0_tw (w : (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ) :
    ∀ δ ∈ (twistedDatum k θ).roots, w δ = 0 → ∀ γ ∈ (twistedDatum k θ).roots, 1 ≤ w γ →
      ∀ x ∈ twistedRootGroup k θ δ, ∀ y ∈ twistedRootGroup k θ γ,
        x * y * x⁻¹ * y⁻¹ ∈ Datum.RFil (twistedDatum k θ) w (w γ) := by
  intro δ hδ hwδ γ hγ hwγ x hx y hy
  by_cases hlin : LinIndepPair δ γ
  · have key := (twistedDatum_steinbergExtras θ hθ).commutator_mem δ hδ γ hγ hlin x hx y hy
    rw [commutatorElement_def] at key
    refine (iSup₂_le fun ε hε => ?_ : (⨆ ε ∈ openCone (twistedDatum k θ).roots δ γ,
      (twistedDatum k θ).rootGroup ε) ≤ Datum.RFil (twistedDatum k θ) w (w γ)) key
    obtain ⟨hεr, a, b, ha, hb, rfl⟩ := hε
    intro z hz
    refine Layer.mem_Fil (twistedDatum k θ).rootGroup (twistedDatum k θ).roots w hεr ?_ hz
    rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, hwδ]
    have h2 : (1 : ℤ) ≤ b := by exact_mod_cast hb
    nlinarith
  · rcases eq_or_eq_neg_of_not_linIndepPair (hA := (twistedDatum k θ).isFiniteType) rfl hδ hγ hlin
      with e | e
    · rw [e] at hwγ; omega
    · rw [e, map_neg] at hwγ; omega

include hθ in
/-- The weight filtration of a weight `w` (levels `≤ 3`, weight-`0` ↔ `wt1`-weight-`0`) is a `RadFilt`
stable under the Levi. -/
theorem radFilt_gen (w : (Fin (twistedDatum k θ).rank → ℤ) →+ ℤ)
    (hbound : ∀ β ∈ (twistedDatum k θ).roots, w β ≤ 3)
    (hw0 : ∀ β, w β = 0 ↔ wt1 β = 0) :
    ∃ h : RadFilt (Datum.RFil (twistedDatum k θ) w 1) (LeviP k θ hθ),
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
        (S := {β | β ∈ (twistedDatum k θ).roots ∧ wt1 β = 0})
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
/-- **Piece A.** The layers of the radical of the maximal parabolic of relative node `1`
(and of its opposite) form `RadFilt`s normalised by the Levi. -/
theorem radFilt_e6t :
    (∃ h : RadFilt (RadP k θ 1) (LeviP k θ hθ), ∀ m : ℕ, h.F m = RadP k θ m) ∧
      ∃ h : RadFilt (NegRadP k θ 1) (LeviP k θ hθ), ∀ m : ℕ, h.F m = NegRadP k θ m := by
  refine ⟨radFilt_gen hθ wt1 (fun β hβ => (f4_lvl_bound β ((mem_roots_iff k θ).1 hβ)).2)
      (fun β => Iff.rfl), radFilt_gen hθ (-wt1) (fun β hβ => ?_) (fun β => ?_)⟩
  · have := (f4_lvl_bound β ((mem_roots_iff k θ).1 hβ)).1
    show -(β (⟨1, by decide⟩ : Fin (Tag.rank .F4))) ≤ 3
    omega
  · show -(β (⟨1, by decide⟩ : Fin (Tag.rank .F4))) = 0 ↔ β (⟨1, by decide⟩ : Fin (Tag.rank .F4)) = 0
    omega

end CFSG.LeanEval.Ore.TwistedE6Core
