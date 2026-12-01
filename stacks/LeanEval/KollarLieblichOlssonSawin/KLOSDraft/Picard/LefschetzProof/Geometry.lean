module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.NPVarGeneric

set_option maxSynthPendingDepth 3

/-!
# Geometric nodes of the Lefschetz cluster

These proved nodes are used by `Picard/Ji/Kernel*.lean` and `Picard/Lefschetz.lean`:
`finiteDimensional_globalSections'` and `npvar_zeroScheme_generic`.  (The abandoned
Ravindra–Srinivas route — base change of the variety and of the linear system, `rs06_algClosed`,
descent of `LefschetzGood`, and `RS06/*` — was deleted as off the critical path.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical CategoryTheory.Limits
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Lefschetz

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  (K : Type u) [Field K] [Algebra k K]

variable (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

-- kept: used by Picard/Ji/Kernel*.lean and Picard/Lefschetz.lean (off-path, Ji untouched).
/-- Global sections of an invertible sheaf on a proper `k`-scheme are finite dimensional
(Stacks `finiteDimensional_globalSections` needs `F.IsCoherent`; an invertible sheaf on a
locally noetherian scheme is coherent). -/
theorem finiteDimensional_globalSections' [IsProper f] [IsLocallyNoetherian X] :
    FiniteDimensional k (Stacks.Bertini.globalSections k f L) :=
  KLOS.Serre.finiteDimensional_globalSections_invertible f L

/-- The base change `ι_K : Z_K ⟶ X_K` of a morphism `ι : Z ⟶ X` of `k`-schemes. -/
def bcMap {Z : Scheme.{u}} (ι : Z ⟶ X) : Bertini.baseChange (ι ≫ f) K ⟶ Bertini.baseChange f K :=
  pullback.lift (pullback.fst _ _ ≫ ι) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

-- kept: used by Picard/Ji/Kernel*.lean and Picard/Lefschetz.lean (off-path, Ji untouched).
/-- **Bertini** (to be provided by `KLOSDraft/Bertini/`: 10.1.2 normality, 10.1.15 irreducibility
and geometric irreducibility of `Z(s)_k̄`): for `X` an `NPVar` of dimension `≥ 2`, `L` ample,
`V` basepoint free, general `Z(s)` is again an `NPVar`. -/
theorem npvar_zeroScheme_generic [Infinite k] {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 2 ≤ topologicalKrullDim X)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (V : Submodule k (Stacks.Bertini.globalSections k f L))
    (hV : IsBasepointFree f L V) :
    IsGenericSet (k := k) {s : V |
      NPVar (zeroLocus f L s.1) k ((Stacks.Divisors.zeroScheme X L (s.1 : Γ(L, ⊤))).subschemeι ≫ f)} :=
  NPGen.npvar_zeroScheme_generic_aux L hX hdim hL V hV

end KLOS.Lefschetz

end
