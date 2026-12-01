module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible

set_option maxSynthPendingDepth 3

/-!
# Base change of a linear system to an extension field (Lefschetz cluster)

Notation for the descent step `k̄ → k` in the proof of `lefschetz_cl_hypersurface`:
`X_K = X ×_k Spec K` (`KLOS.Bertini.baseChange`), `L_K = pr₁^* L`, and `V_K ⊆ Γ(X_K, L_K)` the
`K`-span of the pulled-back sections of `V`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical CategoryTheory.Limits
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Lefschetz

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (K : Type u) [Field K] [Algebra k K]

/-- The structure morphism `X_K ⟶ Spec K`. -/
abbrev bcStruct : Bertini.baseChange f K ⟶ Spec (.of K) :=
  pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- The projection `X_K ⟶ X`. -/
abbrev bcProj : Bertini.baseChange f K ⟶ X :=
  pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))

variable (L : X.Modules)

/-- The pulled-back sheaf `L_K = pr₁^* L` on `X_K`. -/
abbrev bcModule : (Bertini.baseChange f K).Modules :=
  (Scheme.Modules.pullback (bcProj f K)).obj L

variable [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

instance : SheafOfModules.IsInvertible (Bertini.baseChange f K).presheaf
    (Bertini.baseChange f K).ringCatSheaf.2 (bcModule f K L) :=
  isInvertible_pullback' (bcProj f K) L

/-- The pull-back `s ↦ s_K` of a global section of `L` to `X_K`. -/
def bcSec (s : Stacks.Bertini.globalSections k f L) :
    Stacks.Bertini.globalSections K (bcStruct f K) (bcModule f K L) :=
  AlgebraicGeometry.pullbackGlobalSections (bcProj f K) L s

/-- The `K`-linear system `V_K ⊆ Γ(X_K, L_K)` spanned by the pull-backs of the sections of `V`. -/
def bcSystem (V : Submodule k (Stacks.Bertini.globalSections k f L)) :
    Submodule K (Stacks.Bertini.globalSections K (bcStruct f K) (bcModule f K L)) :=
  Submodule.span K (bcSec f K L '' (V : Set _))

end KLOS.Lefschetz

end
