module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Sections
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ExternalProofs.GeomConnTop
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
import StacksFrontier.AlgebraicGeometry.Divisors.ClosedSubschemeDimensionDrop
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Connected
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.GeomIrrNPVar
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.PencilProofs.Trivialize

set_option maxSynthPendingDepth 3

/-!
# Step (3) of `lisci_geomConnected`: wiring the Bertini connectedness theorem.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.ExternalProofs

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

private theorem support_cut {m : ℕ} (L : Fin m → X.Modules) [∀ i, IsInvertibleModule X (L i)]
    (s : ∀ i, Γ(L i, ⊤)) :
    ((KLOS.Bertini.cut ⊥ L s).support : Set X) = ⋂ i, (nonvanishingLocus (L i) (s i))ᶜ := by
  unfold KLOS.Bertini.cut
  rw [Scheme.IdealSheafData.support_sup, Scheme.IdealSheafData.support_bot, 
    Finset.sup_univ_eq_iSup, Scheme.IdealSheafData.support_iSup]
  ext x
  simp only [top_inf_eq, TopologicalSpace.Closeds.coe_iInf, Set.mem_iInter]
  refine forall_congr' fun i => ?_
  have := KLOS.Bertini.Jouanolou.PencilProofs.zeroLocus_eq_compl (s i)
  rw [← this]
  rfl

/-- Step (3): sections `s i` of ample invertible sheaves `L i` on a normal projective geometrically
irreducible variety `X` (dimension `n`), cutting out a closed `W` of dimension `r' > 0` with
`m + r' = n`; then `W` is geometrically connected: `k[W] = k`. -/
theorem geomConn_of_sections (np : NPVar X k f) {m : ℕ} (L : Fin m → X.Modules)
    [∀ i, IsInvertibleModule X (L i)] (hL : ∀ i, Scheme.Modules.IsAmple X (L i))
    (s : ∀ i, Γ(L i, ⊤)) (W : Set X) (hW : IsClosed W)
    (hWeq : W = ⋂ i, (nonvanishingLocus (L i) (s i))ᶜ) {n r' : ℕ}
    (hn : topologicalKrullDim X = n) (hr' : 0 < r') (hWd : topologicalKrullDim W = r')
    (hmn : m + r' = n) :
    letI := gammaAlg (redSubι W ≫ f)
    Function.Bijective (algebraMap k Γ(redSub W, ⊤)) := by
  haveI := np.charZero
  haveI := np.isProper
  haveI : IsNormal X := isNormal_of_isNormalScheme np.normal
  have hsupp : ((KLOS.Bertini.cut ⊥ L s).support : Set X) = W := by
    rw [support_cut, hWeq]
  have hdimC : topologicalKrullDim (KLOS.Bertini.cut ⊥ L s).subscheme = r' := by
    rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion
      (KLOS.Bertini.cut ⊥ L s).subschemeι, Scheme.IdealSheafData.range_subschemeι, hsupp]
    exact hWd
  have hconn := KLOS.Bertini.geometricallyConnected_of_ample_sci f
    (KLOS.Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar np) L hL s
    (by rw [hdimC]; exact_mod_cast hr')
    (by rw [hdimC, hn]; exact_mod_cast hmn)
  exact geomConn_of_ideal np.isProper _ W hW hsupp hconn

end KLOS.Link.ExternalProofs

end
