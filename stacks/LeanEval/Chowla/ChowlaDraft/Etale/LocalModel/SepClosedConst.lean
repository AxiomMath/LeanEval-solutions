module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Global sections of constant sheaves over a separably closed field
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] moduleCat_hasLimitsOfSize

universe u

namespace ChowlaDraft

/-- Over an algebraically closed field, global sections of the constant sheaf on `M` is `M`
(`Γ` is an equivalence, and the constant sheaf functor is its left adjoint, hence its inverse). -/
noncomputable def constSheaf_globalSections_iso' (k : Type u) [Field k] [IsAlgClosed k]
    (Λ : Type) [Ring Λ] (M : ModuleCat.{u + 1} Λ) :
    (etaleModuleGlobalSections.{u, 0} Λ (Spec (.of k))).obj
      ((constantSheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj M) ≅ M := by
  let J := (Spec (.of k)).smallEtaleTopology
  let T : (Spec (.of k)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of k)))
  haveI : IsIso T.hom := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  have hT : IsTerminal T := isTerminalOfIsIsoHom T
  haveI : ((sheafSections J (ModuleCat.{u + 1} Λ)).obj (Opposite.op T)).IsEquivalence :=
    isEquivalence_sheafSections_final_of_isSepClosed k _
  let R := (sheafSections J (ModuleCat.{u + 1} Λ)).obj (Opposite.op T)
  let adj : constantSheaf J (ModuleCat.{u + 1} Λ) ⊣ R := constantSheafAdj J _ hT
  let u₁ := adj.leftAdjointUniq R.asEquivalence.symm.toAdjunction
  exact (Sheaf.ΓNatIsoSheafSections J (ModuleCat.{u + 1} Λ) hT).app _ ≪≫
    R.mapIso (u₁.app M) ≪≫ R.asEquivalence.counitIso.app M

end ChowlaDraft
