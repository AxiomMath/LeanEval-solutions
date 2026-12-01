module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Lie
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.E
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.F4G2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.Twisted
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.SuzukiRee
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.Engine
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.MinIndex
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieMinIndexWeak
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieMinIndex
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Alt

/-!
# Mann–Shalev count for exceptional and Suzuki–Ree socles (bounded-dimension engine)

`classBoundT_lie_exceptional` and `classBoundT_lie_suzukiRee` from `LieC.classBoundT_of_linearModel`
and two per-family inputs (see `BLUEPRINT-MSLie.md`):
* `HasLinearModel N e d`: a faithful `N`-dimensional representation of `d.Group` over a field of
  order `≤ q^e` on which a subgroup of index `≤ 6` of `Aut` acts semilinearly — from the corpus
  automorphism normal forms (`CFSG/LieType/Chevalley/*AutomorphismNormalForm.lean`,
  `OrdinaryEOuterOrder.exists_outer_hom_E`, Suzuki/Ree `OutStructure*`) and the bridges
  `CFSG/Adapters/CatalogueFieldBridges/Exceptional.lean`, `CFSG/Adapters/TauCetiExceptional/*`;
* `exists_uniform_minIndex_lie` (`LieMinIndexWeak.lean`, weak Landazuri–Seitz from the absolute profinite rigidity development's T1
  overlay): proper subgroups have index `m` with `q^(r+1) ≤ m^50`; the remaining groups are finitely
  many (`Quasisimple.finite_exceptionalIdx`) and handled by `classBoundT_of_card_le`.
-/

@[expose] public section

namespace NikolovSegal.MS

open TauCeti

universe u

theorem not_classical_of_exc (d : ValidLieTypeIndex) (h : LieExceptional d ∨ LieSuzukiRee d) :
    ¬ Quasisimple.LieOut.IsClassicalIdx d.1 := by
  obtain ⟨idx, hv⟩ := d
  cases idx <;> first
    | exact fun hc => hc
    | (exfalso; simp only [LieExceptional, LieSuzukiRee] at h; rcases h with h | h <;> exact h)

theorem hasLinearModel_of_exc (d : ValidLieTypeIndex) (h : LieExceptional d ∨ LieSuzukiRee d)
    (hq : 2 < d.1.fieldOrder) : HasLinearModel.{u} 248 3 d := by
  obtain ⟨idx, hv⟩ := d
  cases idx with
  | E6 q => exact linearModel_E6 q hv
  | E7 q => exact linearModel_E7 q hv
  | E8 q => exact linearModel_E8 q hv
  | F4 q => exact linearModel_F4 q hv
  | G2 q => exact linearModel_G2 q hv
  | twistedE6 q => exact linearModel_twistedE6 q hv
  | trialityD4 q => exact linearModel_trialityD4 q hv
  | suzuki m => exact linearModel_suzuki m hv
  | reeG2 m => exact linearModel_reeG2 m hv
  | reeF4 m => exact linearModel_reeF4 m hv
  | tits => simp at hq
  | A _ _ | twistedA _ _ | B _ _ | C _ _ | D _ _ | twistedD _ _ =>
    simp [LieExceptional, LieSuzukiRee] at h

/-- **Assembly.**  For `d` exceptional or Suzuki–Ree: if `q ≤ 10` or `q^r ≤ 27` (or `d = tits`),
finitely many groups (`finite_exceptionalIdx`), `classBoundT_of_card_le`; otherwise the engine
with `N = 248`, `m = q/2`, and `|K| ≤ q^3 ≤ m^6` (`q > 10`, `r ≥ 1`). -/
theorem classBoundT_exc (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C₀ : ℕ,
    ∀ d : ValidLieTypeIndex, (LieExceptional d ∨ LieSuzukiRee d) →
      ClassBoundT C₀ (ULift.{u} d.Group) := by
  obtain ⟨F, hF⟩ := LieC.classBoundT_of_linearModel (boundedGenSimple_of_classification hCFSG)
    (outDerivedBound_of_classification hCFSG)
  have hfin : {d : ValidLieTypeIndex | d.1 ∈ Quasisimple.LieOut.exceptionalIdx 1000}.Finite :=
    (Quasisimple.LieOut.finite_exceptionalIdx 1000).preimage Subtype.val_injective.injOn
  obtain ⟨B, hB⟩ := (hfin.image
    (fun d : ValidLieTypeIndex => Nat.card (MulAut (ULift.{u} d.Group)))).bddAbove
  refine ⟨max B (F 248 150), fun d hd => ?_⟩
  by_cases hmem : d.1 ∈ Quasisimple.LieOut.exceptionalIdx 1000
  · refine ClassBoundT.mono (C := B) ?_ (le_max_left _ _)
    refine classBoundT_of_card_le ?_
    intro A _ _ S' hS ⟨e⟩
    calc Nat.card A ≤ Nat.card (MulAut S') := card_le_card_mulAut_of_isASSocle hS
      _ = Nat.card (MulAut (ULift.{u} d.Group)) := Nat.card_congr (MulAut.congr e).toEquiv
      _ ≤ B := hB ⟨d, hmem, rfl⟩
  · have hc : ¬ Quasisimple.LieOut.IsClassicalIdx d.1 := not_classical_of_exc d hd
    have hq : 1000 < d.1.fieldOrder := by
      by_contra hle
      exact hmem (Quasisimple.LieOut.mem_exceptionalIdx d (not_lt.mp hle) hc)
    have hmod := hasLinearModel_of_exc.{u} d hd (by omega)
    obtain ⟨K, _, _, ⟨D⟩, hK⟩ := hmod
    obtain ⟨hf, hs, hnc⟩ := isNonabSimple_ulift'.{u} d
    haveI := hf
    haveI := hs
    obtain ⟨m, hm2, hmin, hqm⟩ := exists_uniform_minIndex_lie d hnc (MulEquiv.ulift)
    have hK6 : Fintype.card K ≤ m ^ 150 := by
      calc Fintype.card K ≤ d.1.fieldOrder ^ 3 := hK
        _ ≤ (d.1.fieldOrder ^ (T1.untwistedRank d.1 + 1)) ^ 3 :=
            Nat.pow_le_pow_left (Nat.le_self_pow (by omega) _) 3
        _ ≤ (m ^ 50) ^ 3 := Nat.pow_le_pow_left hqm 3
        _ = m ^ 150 := by ring
    refine ClassBoundT.mono (C := F 248 150) ?_ (le_max_right _ _)
    exact hF 248 150 (ULift.{u} d.Group) hs hnc K D m hm2 hmin hK6

/-- **Exceptional groups.** -/
theorem classBoundT_lie_exceptional (hCFSG : TauCeti.ClassificationStatement.{u}) :
    ∃ C₀ : ℕ, ∀ d : ValidLieTypeIndex, LieExceptional d →
      ClassBoundT C₀ (ULift.{u} d.Group) := by
  obtain ⟨C₀, h⟩ := classBoundT_exc hCFSG
  exact ⟨C₀, fun d hd => h d (Or.inl hd)⟩

/-- **Suzuki, Ree, Tits.** -/
theorem classBoundT_lie_suzukiRee (hCFSG : TauCeti.ClassificationStatement.{u}) :
    ∃ C₀ : ℕ, ∀ d : ValidLieTypeIndex, LieSuzukiRee d →
      ClassBoundT C₀ (ULift.{u} d.Group) := by
  obtain ⟨C₀, h⟩ := classBoundT_exc hCFSG
  exact ⟨C₀, fun d hd => h d (Or.inr hd)⟩

end NikolovSegal.MS
