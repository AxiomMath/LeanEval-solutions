module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.FibreDimBridge

set_option maxSynthPendingDepth 3

/-!
# R2-DIM: `H^q(Z, ℤ/n)` for a smooth projective genus-one curve `Z` over an algebraically closed
field (Stacks 03RQ transported to Mathlib's small étale site).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace RamanujanPetersson

theorem etaleH_constantZMod_genusOne (K : Type) [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
    (g : Z ⟶ Spec (.of K)) [IsCurve K g] [Smooth g] [IsProjectiveVariety K g]
    (hg : genus g = 1) (n : ℕ) (hn : IsUnit (n : K))
    [HasExt.{1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{1})] :
    Nonempty (Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n)))) 1 ≃+ (Fin 2 → ZMod n)) ∧
    Nonempty (Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n)))) 2 ≃+ ZMod n) ∧
    ∀ q, 3 ≤ q → Subsingleton (Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n)))) q) := by
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small ({Z} : Set Scheme.{0})
  have hZ : B.Contains Z := hB Z rfl
  haveI : HasExt.{0} (Sheaf (SmallEtale.topology B Z hZ) AddCommGrpCat.{0}) :=
    IsGrothendieckAbelian.hasExt _
  obtain ⟨-, -, -, -, -, ⟨e1⟩, ⟨e2⟩, h3⟩ :=
    etaleCohomology_rootsOfUnity_smoothProjectiveCurve_of_genus K Z g B hZ n hn
  rw [hg] at e1
  have b := fun q => mathlibToBoundedAddEquiv B Z hZ n q
  refine ⟨⟨(b 1).trans e1⟩,
    ⟨(b 2).trans e2⟩, fun q hq => ?_⟩
  exact (b q).toEquiv.subsingleton_congr.mpr (h3 q hq)

end RamanujanPetersson
