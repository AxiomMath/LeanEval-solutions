module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Lift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.SectionMeets
public import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.Basic

set_option maxSynthPendingDepth 3

/-!
# The ratio chart of a pencil

For an invertible sheaf `M` and sections `s, t`, on the nonvanishing open of `t` there is a function
`ψ = s/t` such that `s + r t` is nonvanishing at `x` iff `ψ + r` is a unit at `x` (`x ∈ basicOpen`).

## Main results
* `KLOS.Link.Lift.HP.ratio_chart` : existence of `ψ ∈ Γ(X, nonvanishingOpen X M t)` with the above
  property for all global functions `r`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample Stacks.NonvanishingOpen
  Stacks.SectionExtension

universe u

namespace KLOS.Link.Lift.HP

variable {X : Scheme.{u}}

theorem ratio_chart (M : X.Modules) [IsInvertibleModule X M] (s t : Γ(M, ⊤)) :
    ∃ ψ : Γ(X, nonvanishingOpen X M t), ∀ r : Γ(X, ⊤), ∀ x ∈ nonvanishingOpen X M t,
      x ∈ Stacks.Ample.nonvanishingLocus M (s + r • t) ↔
        x ∈ X.basicOpen (ψ + X.presheaf.map (homOfLE (le_top : nonvanishingOpen X M t ≤ ⊤)).op r) := by
  obtain ⟨ψ, hψ, -⟩ := Stacks.NonvanishingSpelling.existsUnique_smul_eq X M t (le_refl _)
    (M.presheaf.map (homOfLE (le_top : nonvanishingOpen X M t ≤ ⊤)).op s)
  refine ⟨ψ, fun r x hx => ?_⟩
  rw [X.mem_basicOpen _ x hx]
  refine Stacks.AmpleAffineAvoidance.mem_nonvanishingLocus_iff_isUnit_of_smul (le_refl _) ?_ hx
  have h1 : resTop (nonvanishingOpen X M t) (s + r • t) = resTop (nonvanishingOpen X M t) s +
      resTop (nonvanishingOpen X M t) (r • t) := map_add _ _ _
  have h2 : resTop (nonvanishingOpen X M t) (r • t) =
      X.presheaf.map (homOfLE (le_top : nonvanishingOpen X M t ≤ ⊤)).op r •
        resTop (nonvanishingOpen X M t) t := by
    first
    | exact PresheafOfModules.map_smul _ _ _ _
    | simp [resTop]
  rw [h1, h2, add_smul]
  exact congrArg (· + _) hψ.symm

end KLOS.Link.Lift.HP
end
