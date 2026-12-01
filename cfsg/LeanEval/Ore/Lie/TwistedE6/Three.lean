module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.EllersGordeev
public import LeanEval.Ore.Lie.TwistedE6.G.Bridge
public import LeanEval.Ore.Lie.TwistedE6.G.FixedCard
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeStubs
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeOmega7
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3Data

/-!
# ²E6(3) : sorried statement (piece of `twistedE6_tiny`, `q = 3`)
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.E6T CFSG.LeanEval.Ore.TwistedE6Core CFSG.ClassicalInvolution.ModelFacts

theorem twistedE6_three (q : TauCeti.PrimePower) (hv : (.twistedE6 q : LieTypeIndex).Valid)
    (hq : q.p ^ q.exponent = 3)
    [Finite (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩) = Set.univ := by
  obtain ⟨k, _, _, θ, hθ, hk, hFr, π, hπ⟩ := e6t_bridge q hv
  have hqc : q.card = 3 := by rw [PrimePower.card_def]; exact hq
  rw [hqc] at hk hFr
  have hfix : Nat.card (fixedFieldE6 θ) = 3 :=
    card_eqLocusField_eq (by norm_num) hk hFr
  haveI : Finite (fixedFieldE6 θ) := Subtype.finite
  have hk9 : Nat.card k = 9 := by rw [hk]; norm_num
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨g, rfl⟩ := hπ c
  have hg : g ∈ commutatorSet (fixedGroup k θ) :=
    rg_class_three hθ g (three_gauss_step1 hθ hfix g)
      (threeCovR_of hθ hk9 hfix (node1_omega hθ hk hFr) (cov3_of hk9 hFr)
        (fun α hα => three_fpf_A hθ hk hFr α hα) (fun α hα => three_fpf_B hθ hk hFr α hα))
      (three_cov1 hθ hk hFr)
  obtain ⟨a, b, hab⟩ := hg
  exact ⟨π a, π b, by rw [← hab]; simp⟩

end CFSG.LeanEval.Ore
