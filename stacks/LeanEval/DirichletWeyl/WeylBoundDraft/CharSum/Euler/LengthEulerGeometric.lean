module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportConnectingMap
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportShortExactHomology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The long exact sequence of `Hⁱ_c` for a short exact sequence of sheaves

For a short exact sequence `0 → G₁ → G₂ → G₃ → 0` of sheaves of `Λ`-modules on `X_étale`
(`X` over a finite field), there are connecting maps `δⁱ : Hⁱ_c(G₃) → Hⁱ⁺¹_c(G₁)` such that
`⋯ → Hⁱ_c(G₁) → Hⁱ_c(G₂) → Hⁱ_c(G₃) → Hⁱ⁺¹_c(G₁) → ⋯` is exact at every spot (`ℤ`-indexed).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DirichletWeylBound.CharSum

open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

variable (Λ : Type) [CommRing Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar]
  [Algebra k kbar]

/-- The long exact sequence of compactly supported cohomology of a short exact sequence of
sheaves (the cohomology functor being `compactSupportSheafCohomology`). -/
theorem exists_longExact_compactSupportSheafCohomology
    {S : ShortComplex (EtaleModules.{u, 0} Λ X)} (hS : S.ShortExact) :
    ∃ δ : ∀ i : ℤ, (compactSupportSheafCohomology Λ f j kbar i).obj S.X₃ ⟶
        (compactSupportSheafCohomology Λ f j kbar (i + 1)).obj S.X₁,
      (∀ i, Function.Exact ((compactSupportSheafCohomology Λ f j kbar i).map S.f).hom
        ((compactSupportSheafCohomology Λ f j kbar i).map S.g).hom) ∧
      (∀ i, Function.Exact ((compactSupportSheafCohomology Λ f j kbar i).map S.g).hom (δ i).hom) ∧
      (∀ i, Function.Exact (δ i).hom
        ((compactSupportSheafCohomology Λ f j kbar (i + 1)).map S.f).hom) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  have : CharP k p := hp
  obtain ⟨n, hpr, hn⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hpr⟩
  refine ⟨fun i => compactSupportSheafδ Λ f j kbar p n hn hS i (i + 1) rfl, ?_, ?_, ?_⟩
  · intro i
    exact exact_homology_compactSupportFrobeniusFunctor_map Λ f j kbar
      (sheafSingleShortComplex_shortExact Λ hS) (plus_single Λ S.X₁) (plus_single Λ S.X₂)
      (plus_single Λ S.X₃) i
  · intro i
    exact exact_compactSupportSheafδ Λ f j kbar p n hn hS i (i + 1) rfl
  · intro i
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) 0).homologySequence_exact₁ _
        (compactSupportFrobeniusTriangle_distinguished.{u, 0} Λ f j kbar p n hn
          (sheafSingleShortComplex_shortExact Λ hS) (plus_single Λ S.X₁) (plus_single Λ S.X₂)
          (plus_single Λ S.X₃)) i (i + 1) rfl)

end DirichletWeylBound.CharSum
