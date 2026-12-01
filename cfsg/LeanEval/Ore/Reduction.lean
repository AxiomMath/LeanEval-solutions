module

public import LeanEval.Ore.Basic
import LeanEval.Ore.Alternating
import LeanEval.Ore.Lie.E6
import LeanEval.Ore.Lie.E7
import LeanEval.Ore.Lie.E8
public import CFSG.Adapters.TauCetiLieModels
import LeanEval.Ore.Lie.F4
import LeanEval.Ore.Lie.G2
import LeanEval.Ore.Lie.POmegaMinus
import LeanEval.Ore.Lie.POmegaOdd
import LeanEval.Ore.Lie.POmegaOdd.Core
import LeanEval.Ore.Lie.POmegaPlus
import LeanEval.Ore.Lie.PSL
import LeanEval.Ore.Lie.PSU
import LeanEval.Ore.Lie.PSp
import LeanEval.Ore.Lie.ReeF4
import LeanEval.Ore.Lie.ReeG2
import LeanEval.Ore.Lie.Suzuki
import LeanEval.Ore.Lie.Tits
import LeanEval.Ore.Lie.TrialityD4
import LeanEval.Ore.Lie.TwistedE6
import LeanEval.Ore.Sporadic.B
import LeanEval.Ore.Sporadic.Co1
import LeanEval.Ore.Sporadic.Co2
import LeanEval.Ore.Sporadic.Co3
import LeanEval.Ore.Sporadic.Fi22
import LeanEval.Ore.Sporadic.Fi23
import LeanEval.Ore.Sporadic.Fi24Prime
import LeanEval.Ore.Sporadic.HN
import LeanEval.Ore.Sporadic.HS
import LeanEval.Ore.Sporadic.He
import LeanEval.Ore.Sporadic.J1
import LeanEval.Ore.Sporadic.J2
import LeanEval.Ore.Sporadic.J3
import LeanEval.Ore.Sporadic.J4
import LeanEval.Ore.Sporadic.Ly
import LeanEval.Ore.Sporadic.M
import LeanEval.Ore.Sporadic.M11
import LeanEval.Ore.Sporadic.M12
import LeanEval.Ore.Sporadic.M22
import LeanEval.Ore.Sporadic.M23
import LeanEval.Ore.Sporadic.M24
import LeanEval.Ore.Sporadic.McL
import LeanEval.Ore.Sporadic.ONan
import LeanEval.Ore.Sporadic.Ru
import LeanEval.Ore.Sporadic.Suz
import LeanEval.Ore.Sporadic.Th
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import CFSG.Adapters.LinearCatalog
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeB2Carrier
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeCCarrier
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinBBridge
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinBOdd
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinDOdd
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDOdd
public import CFSG.Sporadic.Bridge.Catalogue

/-!
# Ore's conjecture: reduction over the classification list

Every listed carrier `i.Group` (`i : TauCeti.CFSGIndex`) that is finite, simple and non-abelian
has every element a commutator. The cyclic branch is excluded by non-commutativity; the other
branches are transported to the family nodes.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti

/-- Transfer the Ore property along an isomorphism, together with the hypotheses. -/
theorem ore_transfer {G H : Type*} [Group G] [Group H] (e : G ≃* H) [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G)
    (h : ∀ [Finite H] [IsSimpleGroup H], ¬ IsMulCommutative H → commutatorSet H = Set.univ) :
    commutatorSet G = Set.univ := by
  haveI := finite_of_mulEquiv e
  haveI : IsSimpleGroup H := e.symm.isSimpleGroup
  exact commutatorSet_eq_univ_of_mulEquiv e (h (not_isMulCommutative_of_mulEquiv e hnc))

/-- Ore's conjecture for every valid Lie-type index `d`: if `d.Group` is a finite, simple, non-abelian group then every element is a commutator; dispatches to the per-family theorems `ore_PSL`, `ore_PSU`, ... after transport along the model isomorphisms. -/
theorem ore_validLieTypeIndex (d : ValidLieTypeIndex) [Finite d.Group] [IsSimpleGroup d.Group]
    (hnc : ¬ IsMulCommutative d.Group) : commutatorSet d.Group = Set.univ := by
  obtain ⟨d, hv⟩ := d
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  have hK := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField
  cases d with
  | A r q =>
    haveI : Fact q.p.Prime := ⟨q.prime_p⟩
    exact ore_transfer (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv) hnc
      (ore_PSL _ _)
  | twistedA r q =>
    exact ore_transfer (CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj r q hv) hnc
      (ore_PSU _ _ _ (by
        have h0 := ValidLieTypeIndex.fieldExponent_pos ⟨.twistedA r q, hv⟩
        rw [GaloisField.card _ _ (by omega)]
        ring) (by omega))
  | B r q =>
    rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | hr3
    · haveI := hK ⟨.B 2 q, hv⟩
      exact ore_transfer (CFSG.QuasithinUnique.SQTK.typeB2GroupEquivStatedProj q hv) hnc
        (ore_PSp _ _)
    · haveI := hK ⟨.B r q, hv⟩
      by_cases hp : q.p = 2
      · exact ore_transfer
          (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj r q hv hp hr3)
          hnc (ore_PSp _ _)
      · exact ore_transfer
          (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd r q hv hp
            hr3) hnc
            (ore_POmegaOdd _ _ hr3 (two_ne_zero_of_card _ q.p q.exponent q.prime_p hp
              (CFSG.Models.card_fixedField_of (d := ⟨.B r q, hv⟩) (LieTypeIndex.characteristic_B r q) (LieTypeIndex.fieldExponent_B r q))))
  | C r q =>
    haveI := hK ⟨.C r q, hv⟩
    exact ore_transfer (CFSG.QuasithinUnique.SQTK.typeCGroupEquivStatedProj r q hv) hnc
      (ore_PSp _ _)
  | D r q =>
    haveI := hK ⟨.D r q, hv⟩
    exact ore_transfer
      (CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid r q hv) hnc
      (ore_POmegaPlus _ ((LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1) _)
  | twistedD r q =>
    haveI := hK ⟨.twistedD r q, hv⟩
    obtain ⟨b, c, hbc, ⟨e⟩⟩ :=
      CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid
        r q hv
    exact ore_transfer e hnc (ore_POmegaMinus _
      ((LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1) _ b c hbc)
  | E6 q => exact ore_lie_E6 q hv hnc
  | E7 q => exact ore_lie_E7 q hv hnc
  | E8 q => exact ore_lie_E8 q hv hnc
  | F4 q => exact ore_lie_F4 q hv hnc
  | G2 q => exact ore_lie_G2 q hv hnc
  | twistedE6 q => exact ore_lie_twistedE6 q hv hnc
  | trialityD4 q => exact ore_lie_trialityD4 q hv hnc
  | suzuki m => exact ore_lie_suzuki m hv hnc
  | reeG2 m => exact ore_lie_reeG2 m hv hnc
  | reeF4 m => exact ore_lie_reeF4 m hv hnc
  | tits => exact ore_lie_tits hv hnc

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for each of the 26 sporadic groups: a finite simple non-abelian `s.Group` has `commutatorSet = univ`; dispatches to the per-group theorems `ore_sporadic_*`. -/
theorem ore_sporadic (s : SporadicName) [Finite s.Group] [IsSimpleGroup s.Group]
    (hnc : ¬ IsMulCommutative s.Group) : commutatorSet s.Group = Set.univ := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group s
  refine ore_transfer e.symm hnc ?_
  intro _ _ hnc'
  cases s
  case M11 => exact ore_sporadic_M11 hnc'
  case M12 => exact ore_sporadic_M12 hnc'
  case M22 => exact ore_sporadic_M22 hnc'
  case M23 => exact ore_sporadic_M23 hnc'
  case M24 => exact ore_sporadic_M24 hnc'
  case J1 => exact ore_sporadic_J1 hnc'
  case J2 => exact ore_sporadic_J2 hnc'
  case J3 => exact ore_sporadic_J3 hnc'
  case J4 => exact ore_sporadic_J4 hnc'
  case Co1 => exact ore_sporadic_Co1 hnc'
  case Co2 => exact ore_sporadic_Co2 hnc'
  case Co3 => exact ore_sporadic_Co3 hnc'
  case Fi22 => exact ore_sporadic_Fi22 hnc'
  case Fi23 => exact ore_sporadic_Fi23 hnc'
  case Fi24Prime => exact ore_sporadic_Fi24Prime hnc'
  case HS => exact ore_sporadic_HS hnc'
  case McL => exact ore_sporadic_McL hnc'
  case He => exact ore_sporadic_He hnc'
  case Ru => exact ore_sporadic_Ru hnc'
  case Suz => exact ore_sporadic_Suz hnc'
  case ONan => exact ore_sporadic_ONan hnc'
  case HN => exact ore_sporadic_HN hnc'
  case Ly => exact ore_sporadic_Ly hnc'
  case Th => exact ore_sporadic_Th hnc'
  case B => exact ore_sporadic_B hnc'
  case M => exact ore_sporadic_M hnc'

/-- Ore's conjecture for every finite simple non-abelian carrier on the classification list. -/
theorem ore_of_index (i : CFSGIndex) [Finite i.Group] [IsSimpleGroup i.Group]
    (hnc : ¬ IsMulCommutative i.Group) : commutatorSet i.Group = Set.univ := by
  cases i with
  | cyclic p hp => exact absurd ⟨⟨mul_comm⟩⟩ hnc
  | alternating n hn => exact ore_alternating n hn
  | lie d => exact ore_validLieTypeIndex d hnc
  | sporadic s => exact ore_sporadic s hnc

/-- Ore's conjecture, conditional on the classification statement. -/
theorem ore_conjecture_of_classification (hCFSG : ClassificationStatement.{0})
    (G : Type*) [Group G] [Finite G] [IsSimpleGroup G] (hG : ¬ IsMulCommutative G) :
    commutatorSet G = Set.univ := by
  obtain ⟨i, ⟨e⟩⟩ := classificationStatement_iff.1 (classificationStatement_of_zero hCFSG) G
  exact ore_transfer e hG fun hnc => ore_of_index i hnc

end CFSG.LeanEval.Ore
