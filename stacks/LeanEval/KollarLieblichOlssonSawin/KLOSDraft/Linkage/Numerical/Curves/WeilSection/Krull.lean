module

public import StacksFrontier.AlgebraicGeometry.Divisors.LocallyPrincipalLowDimensionalPoint
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.TensorPowerClass

set_option maxSynthPendingDepth 3

/-!
# Krull's principal ideal theorem for zero schemes of sections

Every point of the zero scheme of a section of an invertible module is a specialization of a
point of the zero scheme of coheight at most one.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS

attribute [local instance] isInvertible_sheafObj_of_presheaf

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- **Krull.** Every point of a locally principal closed subscheme specializes from a point of
it of coheight at most one. -/
theorem exists_specializes_coheight_le_one_of_isLocallyPrincipal (D : X.IdealSheafData)
    (hD : Stacks.Divisors.IsLocallyPrincipal D) {x : X} (hx : x ∈ D.support) :
    ∃ y ∈ D.support, y ⤳ x ∧ coheight y ≤ 1 := by
  obtain ⟨W, hxW, ⟨e, he⟩⟩ := hD x
  have hWa : IsAffineOpen (W : X.Opens) := W.2
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian W
  set P := hWa.primeIdealOf ⟨x, hxW⟩ with hP
  have hPx : hWa.fromSpec P = x := hWa.fromSpec_primeIdealOf ⟨x, hxW⟩
  have hzero := (Scheme.IdealSheafData.mem_support_iff_of_mem hxW).1 hx
  have heP : e ∈ P.asIdeal := by
    have hex : x ∉ X.basicOpen e :=
      (X.mem_zeroLocus_iff _ _).1 hzero e (by rw [he]; exact Ideal.mem_span_singleton_self e)
    by_contra hnot
    apply hex
    rw [← hPx]
    change (P : Spec Γ(X, W)) ∈ hWa.fromSpec ⁻¹ᵁ X.basicOpen e
    rw [hWa.fromSpec_preimage_basicOpen]
    exact hnot
  obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le
    (I := Ideal.span {e}) (J := P.asIdeal) ((Ideal.span_singleton_le_iff_mem _).2 heP)
  have hQprime : Q.IsPrime := hQmin.1.1
  have hQht : Q.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {e}) Q hQmin
  let y : Spec Γ(X, W) := (⟨Q, hQprime⟩ : PrimeSpectrum Γ(X, W))
  have hyW : hWa.fromSpec y ∈ (W : X.Opens) := hWa.range_fromSpec.subset ⟨y, rfl⟩
  refine ⟨hWa.fromSpec y, ?_, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyW, Scheme.mem_zeroLocus_iff, he]
    intro s hs hsy
    have hsQ : s ∈ Q := hQmin.1.2 hs
    have hmem : y ∈ hWa.fromSpec ⁻¹ᵁ X.basicOpen s := hsy
    rw [hWa.fromSpec_preimage_basicOpen] at hmem
    exact hmem hsQ
  · rw [← hPx]
    exact ((PrimeSpectrum.le_iff_specializes (R := Γ(X, W)) y P).1 hQP).map
      hWa.fromSpec.continuous
  · have hinj : hWa.primeIdealOf ⟨hWa.fromSpec y, hyW⟩ = y := by
      have : IsOpenImmersion hWa.fromSpec := hWa.isOpenImmersion_fromSpec
      exact hWa.fromSpec.isOpenEmbedding.injective
        (hWa.fromSpec_primeIdealOf ⟨hWa.fromSpec y, hyW⟩)
    let := X.presheaf.algebra_section_stalk ⟨hWa.fromSpec y, hyW⟩
    have hdim : ringKrullDim (X.presheaf.stalk (hWa.fromSpec y)) ≤ 1 := by
      rw [(hWa.isLocalization_stalk ⟨hWa.fromSpec y, hyW⟩).ringKrullDim_eq_height, hinj]
      exact_mod_cast hQht
    rw [ringKrullDim_stalk_eq_coheight] at hdim
    exact_mod_cast hdim

/-- **Krull** for the zero scheme of a section of an invertible module. -/
theorem exists_specializes_coheight_le_one_of_mem_zeroScheme (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] (σ : Γ(N, ⊤)) {x : X}
    (hx : x ∈ (Stacks.Chow.zeroSchemeOfSection X N σ).support) :
    ∃ y ∈ (Stacks.Chow.zeroSchemeOfSection X N σ).support, y ⤳ x ∧ coheight y ≤ 1 :=
  exists_specializes_coheight_le_one_of_isLocallyPrincipal _
    (isLocallyPrincipal_zeroScheme X N σ) hx

end KLOS

end
