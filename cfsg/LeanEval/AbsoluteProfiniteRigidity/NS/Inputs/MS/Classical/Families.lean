module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Lie
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Alt
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.PSLAssembly
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
public import CFSG.ClassicalGroups.Unitary.Simple
public import CFSG.Adapters.CatalogueFieldBridges.Linear
public import CFSG.Adapters.CatalogueFieldBridges.Orthogonal
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinBOdd
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinBBridge
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.PSL2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.Engine
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieModels.Semilinear
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen

/-!
# Mann–Shalev count for classical socles: per family

`BLUEPRINT-MSClassical.md`.  Type `A` from `MS.PSL.classBoundT_psl` (rank `≥ 2`, via the bridge
`nonempty_projectiveSL_mulEquiv_lie`) and `classBoundT_psl2` (rank 1: bounded dimension, engine
`LieC.classBoundT_of_linearModel` with the adjoint model of `PSL_2` and
`linear_two_outer_order_divisor`).  The form families (`²A, B, C, D, ²D`) are open leaves
(same three schemes as `PSL`, with orbit counts by the classification of forms over finite
fields; to be blueprinted).
-/

@[expose] public section

namespace NikolovSegal.MS

open TauCeti CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher CFSG.Open

universe u

/-- `ClassBoundT` is invariant under isomorphism of the socle type. -/
theorem ClassBoundT.of_mulEquiv {C : ℕ} {S T : Type u} [Group S] [Group T] (e : S ≃* T)
    (h : ClassBoundT C S) : ClassBoundT C T := by
  intro A _ _ S' hS hne t
  obtain ⟨f⟩ := hne
  exact h A S' hS ⟨f.trans e.symm⟩ t

/-- `PSL_2(q)`: bounded dimension (engine). -/
theorem classBoundT_psl2 (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C : ℕ,
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], 4 ≤ Fintype.card K →
      ClassBoundT C (ULift.{u} (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL 2 K)) := by
  obtain ⟨F, hF⟩ := LieC.classBoundT_of_linearModel (boundedGenSimple_of_classification hCFSG)
    (outDerivedBound_of_classification hCFSG)
  refine ⟨max (F 4 2) (Nat.factorial 3375), ?_⟩
  intro K _ _ _ h4
  have hc : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  let e : ULift.{u} (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL 2 K) ≃*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) K :=
    MulEquiv.ulift.trans (CFSG.LocalAnalysis.ComponentInitial.ProjectivePlane.linearCoordinates 2 1)
  by_cases hbig : 16 ≤ Fintype.card K
  · obtain ⟨D⟩ := PSL2.nonempty_linearModel (K := K)
    obtain ⟨D'⟩ := nonempty_linearModel_of_mulEquiv e.symm D
    obtain ⟨hs, hn⟩ := PSL2.isSimple_not_commutative (F := K) (by omega)
    have hs' : IsSimpleGroup (ULift.{u} (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL 2 K)) :=
      MulEquiv.isSimpleGroup e
    have hn' : ¬ IsMulCommutative (ULift.{u} (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL 2 K)) := by
      intro hcm
      apply hn
      refine ⟨⟨fun a b => ?_⟩⟩
      have := hcm.is_comm.comm (e.symm a) (e.symm b)
      apply e.symm.injective
      simpa using this
    refine (hF 4 2 _ hs' hn' K D' (Fintype.card K / 3) (by omega) ?_ ?_).mono (le_max_left _ _)
    · intro H hH
      have h1 : H.map e.toMonoidHom ≠ ⊤ := by
        intro h
        apply hH
        have := congrArg (Subgroup.comap e.toMonoidHom) h
        rwa [Subgroup.comap_map_eq_self_of_injective e.injective, Subgroup.comap_top] at this
      have h2 := PSL2.le_index (F := K) (by omega) _ h1
      rw [Subgroup.index_map_of_bijective e.bijective] at h2
      rw [← hc]
      simpa [Subgroup.relIndex_top_right] using h2
    · have h1 : 3 * (Fintype.card K / 3) ≤ Fintype.card K := Nat.mul_div_le _ _
      have h2 : Fintype.card K < 3 * (Fintype.card K / 3) + 3 := by omega
      have h3 : 5 ≤ Fintype.card K / 3 := by omega
      nlinarith
  · have hsmall : Fintype.card K ≤ 15 := by omega
    refine (classBoundT_of_card_le (B := Nat.factorial 3375) ?_).mono (le_max_right _ _)
    intro A _ _ S' hS hiso
    obtain ⟨e'⟩ := hiso
    have hcard : Nat.card S' ≤ 3375 := by
      calc Nat.card S' = Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) :=
            Nat.card_congr (e'.trans e).toEquiv
        _ ≤ Nat.card K ^ 3 := PSL2.card_psl2_le K
        _ ≤ 15 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc Nat.card A ≤ Nat.card (MulAut S') := card_le_card_mulAut_of_isASSocle hS
      _ ≤ (Nat.card S').factorial := PSL2.card_mulAut_le_factorial S'
      _ ≤ Nat.factorial 3375 := Nat.factorial_le hcard

/-- Type `A_r(q)`, `r ≥ 1`. -/
theorem classBoundT_typeA (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C₀ : ℕ,
    ∀ d : ValidLieTypeIndex, (∃ r q, d.1 = .A r q) → ClassBoundT C₀ (ULift.{u} d.Group) := by
  obtain ⟨C1, h1⟩ := classBoundT_psl2.{u} hCFSG
  obtain ⟨C2, h2⟩ := PSL.classBoundT_psl (classification_down hCFSG)
    (outDerivedBound_of_classification hCFSG)
  refine ⟨max C1 C2, fun d hd => ?_⟩
  obtain ⟨d, hv⟩ := d
  obtain ⟨r, q, rfl⟩ := hd
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  classical
  letI : Fintype (GaloisField q.p q.exponent) := Fintype.ofFinite _
  have hk : Nat.card (GaloisField q.p q.exponent) = q.card := by
    rw [GaloisField.card q.p q.exponent q.exponent_pos.ne', PrimePower.card_def]
  obtain ⟨e⟩ := CFSG.Adapters.CatalogueFieldBridges.nonempty_projectiveSL_mulEquiv_lie (n := r) q hv hk
  have e' : ULift.{u} (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL (r + 1)
      (GaloisField q.p q.exponent)) ≃* ULift.{u} (ValidLieTypeIndex.Group ⟨.A r q, hv⟩) :=
    MulEquiv.ulift.trans (e.trans MulEquiv.ulift.symm)
  refine ClassBoundT.of_mulEquiv e' ?_
  by_cases h1r : r = 1
  · subst h1r
    have := h1 (GaloisField q.p q.exponent) (by
      rw [← Nat.card_eq_fintype_card, hk]; exact hr.2 rfl)
    exact this.mono (by omega)
  · exact (h2 (r + 1) (by omega) (GaloisField q.p q.exponent)).mono (le_max_right _ _)

end NikolovSegal.MS
