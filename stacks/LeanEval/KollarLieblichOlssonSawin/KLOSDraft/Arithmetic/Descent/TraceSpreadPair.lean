module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Spreading out an abelian variety (and homomorphisms) from an algebraic extension to a finite one

See `blueprint/B-descent-spread-pair.md`.  Generic nodes shared by `descend_constantPair` (NTD side,
`TraceBridge.lean`) and klos-lnt-E123's `spread_trace_pair` (EGA IV §8, `L = ⋃ k₁`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open CategoryTheory (Grp)
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k₀ : Type u} [Field k₀] (L : Type u) [Field L] [Algebra k₀ L]

/-- The morphism `Spec L ⟶ Spec k₁` of a subfield. -/
def specSub (k₁ : IntermediateField k₀ L) : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k₁) :=
  Spec.map (CommRingCat.ofHom (algebraMap k₁ L))

-- (S1) `spread_abelianVariety` is proved in `TraceSpreadAV.lean`.

/-! ### Pairs in functor-of-points form over a general base ring -/

section Pairs

variable (k₀ : Type u) [Field k₀] (S : Type u) [CommRing S] [Algebra k₀ S]
  (J : Over (Spec (CommRingCat.of S))) [GrpObj J]

/-- A *point-level pair* over a field `k₁ ⊇ k₀`: an abelian variety `B/k₁` and a natural family of
group homomorphisms `B(R) → J(R)` for `k₁`- and `S`-algebra structures `θ, ψ` on `R` that agree on
`k₀` (the functor-of-points form of `τ : B × Spec S ⟶ J`, as in `TraceData`). -/
structure PtsPairData (k₁ : Type u) [Field k₁] [Algebra k₀ k₁]
    (B : Over (Spec (CommRingCat.of k₁))) [GrpObj B] where
  τ : ∀ {R : Type u} [CommRing R] (θ : k₁ →+* R) (ψ : S →+* R),
    θ.comp (algebraMap k₀ k₁) = ψ.comp (algebraMap k₀ S) → (PtsAt B θ →* PtsAt J ψ)
  nat : ∀ {R R' : Type u} [CommRing R] [CommRing R'] (θ : k₁ →+* R) (ψ : S →+* R)
    (h : θ.comp (algebraMap k₀ k₁) = ψ.comp (algebraMap k₀ S))
    (ρ : R →+* R') (θ' : k₁ →+* R') (ψ' : S →+* R') (hθ : ρ.comp θ = θ') (hψ : ρ.comp ψ = ψ')
    (h' : θ'.comp (algebraMap k₀ k₁) = ψ'.comp (algebraMap k₀ S)) (x : PtsAt B θ),
    τ θ' ψ' h' (PtsAt.map B ρ hθ x) = PtsAt.map J ρ hψ (τ θ ψ h x)

end Pairs

-- `spread_pair` is stated and proved in `TraceSpreadPairProof.lean`.

end KLOS.Descent

end
