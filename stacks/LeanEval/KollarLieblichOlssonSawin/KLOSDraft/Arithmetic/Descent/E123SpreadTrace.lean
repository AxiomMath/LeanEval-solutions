module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadPair

set_option maxSynthPendingDepth 3

/-!
# `spread_trace_pair`: assembly from `exists_pair_data` (pieces (2)+(3)) and
`spread_trace_pair_of_spread_pair` (piece (4)); see `blueprint/B-descent-E123glue.md`.

**Statement change** w.r.t. the former node in `E123Nodes.lean`: the extra hypothesis
`[Algebra.EssFiniteType F K]` (needed for the finitely generated model of `A`; the only consumer,
`lang_neron_fg_of_nodes`, has it).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- **S (spreading out of the trace pair to a finite subfield, external; EGA IV §8, cf.
`descend_constantPair` in `TraceBridge.lean` / klos-desc-D6b).**  Any pair `(B', τ')` over `F̄`
is defined over a finite `F₂ ⊆ F̄`: there are an abelian variety `B₂/F₂` and an isomorphism
`e : B₂(F̄) ≅ B'(F̄)` such that `θ = τ' ∘ e : B₂(F̄) → A(K')` is `Aut(F̄/F₂)`-equivariant (for every
`σ' ∈ Aut(K'/K)` restricting to `σ ∈ Aut(F̄/F₂)`). -/
theorem spread_trace_pair [CharZero F] [Algebra.EssFiniteType F K] (Fb K' : Type u) [Field Fb] [Field K'] [Algebra F Fb]
    [IsAlgClosure F Fb] [Algebra K K'] [Algebra F K'] [Algebra Fb K'] [IsScalarTower F K K']
    [IsScalarTower F Fb K'] [CharZero K'] (hK' : IsKbar F K Fb K')
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety K A]
    (B' : Over (Spec (CommRingCat.of Fb))) [GrpObj B'] [IsCommMonObj B'] [IsAbelianVariety Fb B']
    (τ' : (baseChangeFun Fb K').obj B' ⟶ (baseChangeFun K K').obj A) [IsMonHom τ'] :
    ∃ (F₂ : IntermediateField F Fb), FiniteDimensional F F₂ ∧
      ∃ (B₂ : Over (Spec (CommRingCat.of F₂))) (_ : GrpObj B₂) (_ : IsCommMonObj B₂)
        (_ : IsAbelianVariety F₂ B₂) (e : Pts B₂ Fb ≃+ Pts B' Fb),
        ∀ (σ : Fb ≃ₐ[F₂] Fb) (σ' : K' ≃ₐ[K] K'),
          (∀ x, σ' (algebraMap Fb K' x) = algebraMap Fb K' (σ x)) →
          ∀ b, ptsBaseChange K' A (trF τ' (e (Pts.map σ.toAlgHom b))) =
            Pts.map σ'.toAlgHom (ptsBaseChange K' A (trF τ' (e b))) :=
  by
  obtain ⟨R, _, _, _, _, _, _, _, 𝒜, _, _, iot, hι, P', hτ'⟩ :=
    exists_pair_data Fb K' hK' A B' τ'
  exact spread_trace_pair_of_spread_pair Fb K' A B' τ' R 𝒜 iot hι P' hτ'

end KLOS.Descent.E123

end
