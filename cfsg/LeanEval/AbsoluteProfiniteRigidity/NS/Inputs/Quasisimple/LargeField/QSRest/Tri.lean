module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Main
public import CFSG.LieType.Steinberg.CentralExt.TrialityClosed
public import CFSG.LieType.Steinberg.TwistedD4.Quasisimple

/-!
# Leaf `Tri`: `³D₄(q)`

`³D₄(q)` is centrally closed for `q ≥ 3` (`triality_exists_section_of_central`); `lie_autCover_twE`
gives `AutCover` for the simple group.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

open TauCeti CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4

universe u

theorem qsr_leaf_Tri : QSRGoal.{u} (fun d => ∃ q, d.1 = .trialityD4 q) := by
  obtain ⟨K₀, M, h⟩ := TwE.lie_autCover_twE
  refine ⟨max K₀ 4, M, fun d hd hK S _ _ hS e => ?_⟩
  have hK' := hK
  have hE := h d (Or.inr hd) (lt_of_le_of_lt (le_max_left _ _) hK)
  have hnab := lie_isNonabSimple d
  haveI := hnab.1
  haveI := hnab.2.1
  obtain ⟨d, hv⟩ := d
  obtain ⟨q, hq⟩ := hd
  simp only at hq
  subst hq
  have hq : ValidLieTypeIndex.fieldOrder ⟨_, hv⟩ = q.card := LieTypeIndex.fieldOrder_trialityD4 q
  obtain ⟨K, _, _, σ, hK, hσ⟩ := TwE.twbridge_exists_field q TwistTag.D4.order (by decide)
  obtain ⟨φ⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.trialityD4 q hv K hK σ.toRingHom hσ
  obtain ⟨f⟩ := TwE.twbridge_transfer (q := q) .D4 K σ hK hσ φ
  have hq3 : 3 ≤ q.card := by rw [hq] at hK'; omega
  have hK3 : Nat.card K = q.card ^ 3 := hK
  have hσ3 : ∀ c, σ.toRingHom c = c ^ q.card := hσ
  have hσ'' : ∀ c, σ.toRingHom c = c ^ (q.p ^ q.exponent) := fun c => by
    rw [hσ3 c, PrimePower.card_def]
  have h3 := (finite_fixed_root_group_perfect TwistTag.D4 q.prime_p q.exponent_pos K
    (by rw [hK3, PrimePower.card_def]; rfl) σ.toRingHom hσ'').2.2.1
  let g : twistedGroup σ.toRingHom ≃* TwE.TwC TwistTag.D4 K σ :=
    (twistedGroupEquivDerived σ.toRingHom (by omega) hK3 hσ3).trans (MulEquiv.subgroupCongr h3)
  have c0 : CenClosed.{0} (twistedGroup σ.toRingHom) := fun E _ _ π hπ hk =>
    CFSG.LieType.Steinberg.CentralExt.TrialityClosed.triality_exists_section_of_central hq3 hK3
      hσ3 hπ hk
  have c0' : CenClosed.{0} (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) :=
    CenClosed.of_mulEquiv (g.trans f.symm) c0
  exact qsr_autCover_of_simple_closed hnab.2.2 c0' c0'.lift hE hS e

end NikolovSegal.Quasisimple.LargeField.QSRest
