module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Induct

set_option maxSynthPendingDepth 3

/-!
# Book 10.2.3 over an algebraically closed field
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow

universe u

namespace KLOS.Bertini.Conn

variable {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [IsProper g]

/-- An irreducible space has only itself as irreducible component. -/
theorem isEquidimOfDim_of_irreducible [IrreducibleSpace Y] {n : ℕ}
    (hn : topologicalKrullDim Y = n) : IsEquidimOfDim Y n := by
  intro C hC
  have : C = Set.univ := by
    have hirr : IsIrreducible (Set.univ : Set Y) := IrreducibleSpace.isIrreducible_univ Y
    exact (hC.2 hirr (Set.subset_univ _)).antisymm (Set.subset_univ _) |>.symm ▸ rfl
  subst this
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Y).isHomeomorph, hn]

include g in
/-- **Book 10.2.3 over an algebraically closed field.** -/
theorem connectedSpace_cut_of_algClosed [IrreducibleSpace Y] {r : ℕ} (L : Fin r → Y.Modules)
    [∀ i, Stacks.Ample.IsInvertibleModule Y (L i)] (hL : ∀ i, Scheme.Modules.IsAmple Y (L i))
    (s : ∀ i, Γ(L i, ⊤)) {n d : ℕ} (hn : topologicalKrullDim Y = n)
    (hd : topologicalKrullDim (cut ⊥ L s).subscheme = d) (hdpos : 0 < d) (hnd : n = r + d) :
    ConnectedSpace (cut ⊥ L s).subscheme := by
  let e : (⊥ : Y.IdealSheafData).subscheme ≃ₜ Y :=
    (asIso (⊥ : Y.IdealSheafData).subschemeι).schemeIsoToHomeo
  have h1 : IsEquidimOfDim (⊥ : Y.IdealSheafData).subscheme n :=
    IsEquidimOfDim.of_homeo e.symm (isEquidimOfDim_of_irreducible hn)
  have h2 : IsConnectedInDim (⊥ : Y.IdealSheafData).subscheme n :=
    IsConnectedInDim.of_homeo e.symm (isConnectedInDim_of_irreducible Y hn)
  exact IsConnectedInDim.connectedSpace
    (connectedInDim_cut g r ⊥ L hL s n n d h1 h2 (by omega) hd hdpos hnd)

end KLOS.Bertini.Conn
