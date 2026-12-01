module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Assembly

set_option maxSynthPendingDepth 3

/-!
# The fundamental theorem of projective geometry

A bijection `ℙ(V) ≃ ℙ(W)` of projective spaces of dimension `≥ 2` (i.e. `dim V ≥ 3`) over fields
`K`, `L` which preserves collinearity in both directions is induced by a semilinear isomorphism
`V ≃ W` over a field isomorphism `K ≃ L` (KLOS Theorem 1.1.2; Artin, *Geometric Algebra*, II.10).
-/

@[expose] public noncomputable section

universe u v

namespace KLOS

variable {K L : Type u} {V W : Type v} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- **Fundamental theorem of projective geometry.** -/
theorem exists_semilinear_of_collinear [FiniteDimensional K V] (hV : 3 ≤ Module.finrank K V)
    (f : Projectivization K V ≃ Projectivization L W)
    (hf : ∀ p q r, ProjCollinear p q r ↔ ProjCollinear (f p) (f q) (f r)) :
    ∃ (σ : K ≃+* L) (g : V →ₛₗ[(σ : K →+* L)] W), Function.Bijective g ∧
      ∀ (v : V) (hv : v ≠ 0) (hgv : g v ≠ 0), f (Projectivization.mk K v hv) =
        Projectivization.mk L (g v) hgv :=
  exists_semilinear_aux hV f hf

end KLOS

end
