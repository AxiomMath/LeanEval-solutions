module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Dim

set_option maxSynthPendingDepth 3

/-!
# N2: finiteness instances for `P = X ×_k Z`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.MinimalFamily

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {d : ℕ} (m : MinimalFamily f d)

/-- The structure morphism `P → Spec k`. -/
abbrev gP : fprod f m.fam.g ⟶ Spec (.of k) := pullback.snd f m.fam.g ≫ m.fam.g

instance instLFTZ : LocallyOfFiniteType m.fam.g := m.fam.locallyOfFiniteType

instance instAffZ : IsAffine m.fam.Z := m.fam.isAffine

instance instQCZ : QuasiCompact m.fam.g := inferInstance

instance instLFTP [IsProper f] : LocallyOfFiniteType m.gP := inferInstance

instance instQCP [IsProper f] : QuasiCompact m.gP := inferInstance

instance instNoeP [IsProper f] : IsNoetherian (fprod f m.fam.g) := by
  have : IsLocallyNoetherian (fprod f m.fam.g) := inferInstance
  have : CompactSpace (fprod f m.fam.g) :=
    QuasiCompact.compactSpace_of_compactSpace m.gP
  exact {}

instance instNoetherianSpaceP [IsProper f] :
    TopologicalSpace.NoetherianSpace (fprod f m.fam.g) := inferInstance

theorem fst_comp : pullback.fst f m.fam.g ≫ f = m.gP := pullback.condition

end KLOS.Chow.MinimalFamily

end
