module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDTrace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RestrictSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDataOfPtsProof

set_option maxSynthPendingDepth 3

/-!
# D-iii: from a point-level pair over a finite `k₁` to a `TraceData` (stub for D6b)

`traceDataOfPtsPair` packages a `PtsPairData k (k[X]_{fg}) J'' k₁ B₁` (J'' an abelian scheme over
`k[X]_{fg}`, e.g. `baseChangeOver (resMap g) J`, `B₁` an abelian variety over a finite `k₁/k`)
as a `TraceData (f*g) J''` with the same `k₁`, `B`, and the same functor-of-points map
`τ`.  Needs: `𝒜 = B₁ ×_{k₁} Spec(k₁⊗k[X]_{fg})`, `𝒥 = J''_{k₁}` as `Over` objects with the
natural iso `eA`, `eJ` (Yoneda / pullback adjunction), and `τsch` from
`TraceSpreadYonedaProof.exists_sch_of_ptsPair`.  Owner: D6b (klos-desc-D6b).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial KLOS.Neron.Spec
open scoped TensorProduct

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- **D-iii (stub, for D6b).** Repackage the output of `spread_pair` as a `TraceData`.  Input: a finite
subextension `k₁ ⊆ L` of `L/k` (here `L = k̄`), an abelian variety `B₁/k₁`, a point-level pair `P₁`
over `k₁` for `J''/Spec S` (`S = k[X]_h`, `h = f*g`; `J'' = baseChangeOver (resMap g) J`), an abelian variety `B'/L`
with a pair `P'`, and a group isomorphism `e` natural in the `L`-algebra `R` with `P'.τ (e x) = P₁.τ x`
(exactly the conclusion of `spread_pair`).  Output: `Tr : TraceData h J''` (take `Tr.k₁ := ↥k₁`,
`Tr.B := B₁`, `𝒜 := B₁ ×_{k₁} Spec(k₁⊗S)`, `𝒥 := J''_{k₁}`, `τsch` from
`exists_sch_of_ptsPair P₁`) together with `ι₀ : Tr.k₁ →ₐ[k] L` and the same iso/compatibility,
now stated for `Tr` (`Tr.τ` is the derived functor-of-points map). -/
theorem exists_traceData_of_ptsPair (h : k[X])
    (J'' : Over (Spec (CommRingCat.of (Localization.Away h)))) [GrpObj J''] [IsCommMonObj J'']
    [IsAbelianScheme J'']
    (L : Type u) [Field L] [Algebra k L] (k₁ : IntermediateField k L) [FiniteDimensional k k₁]
    (B₁ : Over (Spec (CommRingCat.of k₁))) [GrpObj B₁] [IsCommMonObj B₁] [IsAbelianScheme B₁]
    (P₁ : PtsPairData k (Localization.Away h) J'' k₁ B₁)
    (B' : Over (Spec (CommRingCat.of L))) [GrpObj B'] [IsCommMonObj B']
    (P' : PtsPairData k (Localization.Away h) J'' L B')
    (e : ∀ {R : Type u} [CommRing R] (θ : L →+* R),
      PtsAt B₁ (θ.comp (algebraMap k₁ L)) ≃* PtsAt B' θ)
    (he_nat : ∀ {R R' : Type u} [CommRing R] [CommRing R'] (θ : L →+* R) (ρ : R →+* R')
      (x : PtsAt B₁ (θ.comp (algebraMap k₁ L))),
      e (ρ.comp θ) (PtsAt.map B₁ ρ (RingHom.comp_assoc (algebraMap k₁ L) θ ρ).symm x) =
        PtsAt.map B' ρ rfl (e θ x))
    (he_tau : ∀ {R : Type u} [CommRing R] (θ : L →+* R) (ψ : Localization.Away h →+* R)
      (hh : θ.comp (algebraMap k L) = ψ.comp (algebraMap k (Localization.Away h)))
      (x : PtsAt B₁ (θ.comp (algebraMap k₁ L))),
      P'.τ θ ψ hh (e θ x) =
        P₁.τ (θ.comp (algebraMap k₁ L)) ψ (by rw [RingHom.comp_assoc]; exact hh) x) :
    ∃ (Tr : TraceData h J'') (ι₀ : Tr.k₁ →ₐ[k] L)
      (e' : ∀ {R : Type u} [CommRing R] (θ : L →+* R),
        PtsAt Tr.B (θ.comp ι₀.toRingHom) ≃* PtsAt B' θ),
      (∀ {R R' : Type u} [CommRing R] [CommRing R'] (θ : L →+* R) (ρ : R →+* R')
        (x : PtsAt Tr.B (θ.comp ι₀.toRingHom)),
        e' (ρ.comp θ) (PtsAt.map Tr.B ρ (RingHom.comp_assoc ι₀.toRingHom θ ρ).symm x) =
          PtsAt.map B' ρ rfl (e' θ x)) ∧
      ∀ {R : Type u} [CommRing R] (θ : L →+* R) (ψ : Localization.Away h →+* R)
        (hh : θ.comp (algebraMap k L) = ψ.comp (algebraMap k (Localization.Away h)))
        (x : PtsAt Tr.B (θ.comp ι₀.toRingHom)),
        P'.τ θ ψ hh (e' θ x) =
          Tr.τ (θ.comp ι₀.toRingHom) ψ (by rw [RingHom.comp_assoc]
                                           exact (by simpa [RingHom.comp_assoc] using hh)) x := by
  refine ⟨TD.mk h J'' k₁ B₁ P₁, k₁.val, fun θ => e θ, fun θ ρ x => he_nat θ ρ x,
    fun θ ψ hh x => ?_⟩
  exact (he_tau θ ψ hh x).trans (TD.mk_τ h J'' k₁ B₁ P₁ _ ψ _ x).symm

end KLOS.Descent

end
