module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Common
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.AmpleXres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.XresBasic

set_option maxSynthPendingDepth 3

/-!
# Leaves of `exists_curve_over_residue` (book 10.2.7, 10.2.8, 10.2.9, 10.2.3)

`K = κ(p)`, `X_K = X ×_k Spec K` (`Xres`), `P = {p̃, q̃} ⊂ X_K` the two closed points `range resSec`,
`range resPt`.  The curve `W` is a general complete intersection `⋂_{i<n-1} Z(s_i)` with
`s_i ∈ V_m(P) = H⁰(X_K, L'^m ⊗ I_P)`, `L'` ample on `X_K`.  Genericity statements:
* over `K` (Bertini through points `bertini_points_ci`, + `leaf_gammaK` below);
* over `k` for the `k`-vector space `V_m(P)^{n-1}` (a `K`-space, hence a `k`-space): `leaf_closedImm`
  (the Weil-restriction dimension count 10.2.7 + 10.2.8) and `isGeneral_restrict` (Weil descent of a
  `K`-open to a `k`-open).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Link.Res

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))



section Base

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- **A1.** `X_K` is a normal projective `K`-variety, `K` algebraically closed in `K(X_K)`
(`X` normal projective, `k` algebraically closed in `k(X)`, `K/k` finite separable, char `0`:
`X_K` is geometrically integral and normal as `K/k` is étale). -/
theorem npvar_Xres (hX : NPVar X k f) (p : X) (hp : IsClosed {p}) :
    NPVar (Xres f p) (KK p) (resG' f p) :=
  npvar_Xres' f hX p hp

/-- **A2.** `dim X_K = dim X` (finite flat base change). -/
theorem dim_Xres (hX : NPVar X k f) (p : X) (hp : IsClosed {p}) :
    topologicalKrullDim (Xres f p) = topologicalKrullDim X :=
  dim_Xres' f hX p hp

/-- **A3.** The points `p̃, q̃` of `X_K` are closed and `p̃` is nonsingular when `p` is
(`K/k` étale). -/
theorem Xres_points (hX : NPVar X k f) (p q : X) (hp : IsClosed {p}) (hq : IsClosed {q})
    (hpns : p ∈ nonsingularLocus X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) :
    (∀ x ∈ Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ), IsClosed {x}) ∧
    (Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)).Finite ∧
    ∃ p₀ ∈ Set.range (resSec f p), p₀ ∈ nonsingularLocus (Xres f p) :=
  Xres_points' f hX p hp q hq hpns φ hφ

/-- **A4.** `X_K` carries an ample invertible module (it is projective over `K`). -/
theorem exists_ample_Xres (hX : NPVar X k f) (p : X) (hp : IsClosed {p}) :
    ∃ (L' : (Xres f p).Modules) (_ : IsInvertibleModule (Xres f p) L'),
      Scheme.Modules.IsAmple (Xres f p) L' :=
  by
  have h1 : IsProjectiveMorphism f := isProjectiveMorphism_of_isProjectiveHom hX.proj
  exact exists_ample_of_isProjectiveMorphism
    (g := resG' f p) (h1.baseChange (Spec.map (resHom f p)))

end Base

end KLOS.Link.Res

end
