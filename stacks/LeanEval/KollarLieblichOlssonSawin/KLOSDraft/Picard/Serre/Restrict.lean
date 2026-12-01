module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.AmpleSurjectiveThickening.ObstructionVanishing

set_option maxSynthPendingDepth 3

/-!
# Serre vanishing consequence (S1): sections of `L^m` surject onto sections over a closed subscheme

For `X` proper over a field `k`, `L` ample invertible and `C` a closed subscheme (ideal sheaf
`C : X.IdealSheafData`), `H¹(X, ℐ_C ⊗ L^m) = 0` for `m ≫ 0` (Serre vanishing), so by the long exact
cohomology sequence of `0 → ℐ_C ⊗ L^m → L^m → ι_* ι^* L^m → 0` the restriction
`Γ(X, L^m) → Γ(C, ι^* L^m)` is surjective.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Serre

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- **(S1)** Restriction of sections of `L^m` to a closed subscheme is surjective for `m ≫ 0`. -/
theorem exists_surjective_resSec (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (C : X.IdealSheafData) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → Function.Surjective (resSec C.subschemeι (tpow X L m)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨n₀, hn₀⟩ := Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple L f hL
    _ (Stacks.AmpleSurjectiveThickening.isCoherent_idealSheaf C.subschemeι)
  refine ⟨n₀, fun m hm => ?_⟩
  haveI : Stacks.Ample.IsInvertibleModule X (tpow X L m) :=
    Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower _ _ _ _
  exact Stacks.AmpleSurjectiveThickening.surjective_pullbackGlobalSection_of_isZero_h1
    C.subschemeι (tpow X L m) (hn₀ m 1 hm Nat.one_pos)

end KLOS.Serre

end
