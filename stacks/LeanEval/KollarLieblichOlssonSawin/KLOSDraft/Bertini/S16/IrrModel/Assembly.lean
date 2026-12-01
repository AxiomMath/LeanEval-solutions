module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.IrrModel.Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.IrrModel.Setup
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.IrrModel.Helpers
import StacksFrontier.AlgebraicGeometry.Duality.Lichtenbaum.VarietyTopCohomology
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Bertini 10.1.16(1): assembly of the projective model from the leaves of `IrrModel`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme Stacks.ProjectiveFromSections KLOS.Bertini

universe u

namespace KLOS.Bertini.S16.IrrModel

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem exists_irreducible_model_uniform [CharZero k] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)]
      (Z : X.IdealSheafData), IsIntegral Z.subscheme →
      (2 : WithBot ℕ∞) ≤ topologicalKrullDim Z.subscheme →
      ¬ ((Z.support : Set X) ⊆ W.support) →
      ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsProper g)
        (M : Y.Modules) (_ : IsInvertibleModule Y M) (VY : LinSys g M)
        (_ : FiniteDimensional k VY) (ρ : vanishingSections k f W L n →ₗ[k] VY)
        (φ : ((Z.support : Set X) \ (W.support : Set X) : Set X) → Y),
        Scheme.Modules.IsAmple Y M ∧ IsBaseFree VY ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim Y ∧
        Function.Surjective ρ ∧ Topology.IsOpenEmbedding φ ∧
        (∀ s, φ ⁻¹' locus (ρ s) = {x | x.1 ∈ zeroLocus (tensorPowModule X L n) (sec s)}) := by
  obtain ⟨n₀, hn₀⟩ := exists_bound_generatesOffSupport_and_isImmersion k f W
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL)
  refine ⟨n₀, fun n hn _ Z hZint hZdim hZW => ?_⟩
  obtain ⟨h, himm⟩ := hn₀ n hn
  classical
  -- a basis of `V_n(W)`
  have hV : ∃ N : ℕ, Module.finrank k (vanishingSections k f W L n) = N + 1 := by
    by_cases hV0 : Module.finrank k (vanishingSections k f W L n) = 0
    · exfalso
      obtain ⟨x, hxZ, hxW⟩ := Set.not_subset.1 hZW
      obtain ⟨t, ht⟩ := exists_sec_notMem_zeroLocus' (k := k) (f := f) (L := L)
        W n h x hxW
      have : Subsingleton (vanishingSections k f W L n) := Module.finrank_zero_iff.1 hV0
      obtain rfl : t = 0 := Subsingleton.elim _ _
      have hx' := (notMem_zeroLocus_iff' _ _).1 ht
      have h2 := Stacks.NonvanishingOpen.coe_nonvanishingOpen X (tensorPowModule X L n)
        (sec (0 : vanishingSections k f W L n))
      exact ne_zero_of_mem_nvOpen _ (h2 ▸ hx') rfl
    · exact Nat.exists_eq_succ_of_ne_zero hV0
  obtain ⟨N, hN⟩ := hV
  let b : Module.Basis (Fin (N + 1)) k (vanishingSections k f W L n) :=
    (Module.finBasis k (vanishingSections k f W L n)).reindex (finCongr hN)
  obtain ⟨T, g, hTint, hTft, hTqc, M, hM, c, hc, hTim, e, hdimeq, hcomp⟩ :=
    setup_data f W Z hZint hZW n h b (himm N b).1
  obtain ⟨Y, gY, hY, hYp, M', hM', VY, hVY, ρ', ι, hι, hamp, hbf, hρ', hloc⟩ :=
    exists_model_of_immersion g c hc hTim
  haveI := hι
  refine ⟨Y, gY, hY, hYp, M', hM', VY, hVY, ρ'.comp b.equivFun.toLinearMap,
    fun x => ι.base (e x), hamp, hbf, ?_, hρ'.comp b.equivFun.surjective, ?_, ?_⟩
  · haveI : Nonempty T := inferInstance
    haveI : LocallyOfFiniteType gY := inferInstance
    rw [Stacks.Duality.Lichtenbaum.topologicalKrullDim_eq_of_isOpenImmersion k ι gY, ← hdimeq]
    exact two_le_dim_offBase f W Z hZint hZdim hZW
  · exact ι.isOpenEmbedding.comp e.isOpenEmbedding
  · intro s
    ext x
    exact (Set.ext_iff.1 (hloc (b.equivFun s)) (e x)).trans (hcomp s x)


theorem exists_irreducible_model_aux [CharZero k] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (W Z : X.IdealSheafData)
    (hZint : IsIntegral Z.subscheme)
    (hZdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Z.subscheme)
    (hZW : ¬ ((Z.support : Set X) ⊆ W.support)) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsProper g)
        (M : Y.Modules) (_ : IsInvertibleModule Y M) (VY : LinSys g M)
        (_ : FiniteDimensional k VY) (ρ : vanishingSections k f W L n →ₗ[k] VY)
        (φ : ((Z.support : Set X) \ (W.support : Set X) : Set X) → Y),
        Scheme.Modules.IsAmple Y M ∧ IsBaseFree VY ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim Y ∧
        Function.Surjective ρ ∧ Topology.IsOpenEmbedding φ ∧
        (∀ s, φ ⁻¹' locus (ρ s) = {x | x.1 ∈ zeroLocus (tensorPowModule X L n) (sec s)}) := by
  obtain ⟨n₀, hn₀⟩ := exists_irreducible_model_uniform f hL W
  exact ⟨n₀, fun n hn _ => hn₀ n hn Z hZint hZdim hZW⟩

end KLOS.Bertini.S16.IrrModel

end
