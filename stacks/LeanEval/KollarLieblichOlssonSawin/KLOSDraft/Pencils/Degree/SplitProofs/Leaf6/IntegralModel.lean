module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# Integral finite models of open immersions

Part of leaf 6 of the splitting argument. Given an open immersion `j : Y' ⟶ T` of an integral
scheme into a scheme finite over an integral affine `S`, replace `T` by the scheme-theoretic
closure `T₀` of the image: `T₀` is integral, `Y' → T₀` is an open immersion, `T₀ → S` is finite,
and the composite to `S` is unchanged.

## Main results
* `KLOS.Split.L6.vanishing_le_ker` : the vanishing ideal of the closure of the range lies in `j.ker`.
* `KLOS.Split.L6.isOpenImmersion_of_comp_closedImmersion` : if `g ≫ i` is an open immersion and `i` a closed
  immersion, then `g` is an open immersion.
* `KLOS.Split.L6.exists_integral_finite_model` : the integral finite model `T₀` described above.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Classical

universe u

namespace KLOS.Split.L6

open Scheme.IdealSheafData in
theorem vanishing_le_ker {Y' T : Scheme.{u}} [IsReduced Y'] (j : Y' ⟶ T) :
    vanishingIdeal (Closeds.closure (Set.range j)) ≤ j.ker := by
  refine le_ofIdeals_iff.mpr fun U x hx => ?_
  have hx' : x ∈ PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (Closeds.closure (Set.range j) : Set T)) := hx
  rw [RingHom.mem_ker]
  apply eq_zero_of_basicOpen_eq_bot
  rw [← Scheme.preimage_basicOpen, eq_bot_iff]
  intro y hy
  exfalso
  have hyx : j y ∈ T.basicOpen x := hy
  have hyU : j y ∈ (U : Set T) := T.basicOpen_le x hyx
  rw [← U.2.range_fromSpec] at hyU
  obtain ⟨p, hp⟩ := hyU
  have hpZ : p ∈ U.2.fromSpec ⁻¹' (Closeds.closure (Set.range j) : Set T) := by
    show U.2.fromSpec p ∈ closure (Set.range j)
    rw [hp]; exact subset_closure ⟨y, rfl⟩
  have h1 := (PrimeSpectrum.mem_vanishingIdeal _ _).mp hx' p hpZ
  have h2 : p ∈ U.2.fromSpec ⁻¹ᵁ T.basicOpen x := by
    show U.2.fromSpec p ∈ T.basicOpen x
    rw [hp]; exact hyx
  rw [U.2.fromSpec_preimage_basicOpen] at h2
  exact h2 h1

/-- If `g ≫ i` is an open immersion with `i` a closed immersion, then `g` is an open immersion. -/
theorem isOpenImmersion_of_comp_closedImmersion {A B C : Scheme.{u}} (g : A ⟶ B) (i : B ⟶ C)
    [IsClosedImmersion i] [IsOpenImmersion (g ≫ i)] : IsOpenImmersion g := by
  have : IsPreimmersion g := IsPreimmersion.of_comp g i
  have hrange : Set.range g = i ⁻¹' Set.range (g ≫ i) := by
    ext b
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, i.isClosedEmbedding.injective ha⟩
  have hopen : IsOpen (Set.range g) := by
    rw [hrange]; exact (g ≫ i).isOpenEmbedding.isOpen_range.preimage i.continuous
  refine IsOpenImmersion.iff_isIso_stalkMap.mpr ⟨⟨g.isEmbedding, hopen⟩, fun x => ?_⟩
  have h1 : IsIso ((g ≫ i).stalkMap x) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at h1
  have hb := (ConcreteCategory.bijective_of_isIso ((g ≫ i).stalkMap x))
  rw [Scheme.Hom.stalkMap_comp] at hb
  have ha := Scheme.Hom.stalkMap_surjective i (g x)
  have hb' := Scheme.Hom.stalkMap_surjective g x
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, hb'⟩
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨v, rfl⟩ := ha u
  have : (CommRingCat.Hom.hom (i.stalkMap (g x) ≫ g.stalkMap x)) v = 0 := by
    simpa using hu
  have h0 : v = 0 := hb.1 (a₁ := v) (a₂ := 0) (by rw [map_zero]; exact this)
  rw [h0, map_zero]

theorem exists_integral_finite_model {S Y' T : Scheme.{u}} [IsIntegral S] [IsAffine S]
    [IsIntegral Y'] (j : Y' ⟶ T) [IsOpenImmersion j] (π' : T ⟶ S) [IsFinite π'] :
    ∃ (T₀ : Scheme.{u}) (_ : IsIntegral T₀) (j₀ : Y' ⟶ T₀) (π₀ : T₀ ⟶ S),
      IsOpenImmersion j₀ ∧ IsFinite π₀ ∧ j₀ ≫ π₀ = j ≫ π' := by
  let I : T.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range j))
  have hlift : I.subschemeι.ker ≤ j.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]; exact vanishing_le_ker j
  let j₀ : Y' ⟶ I.subscheme := IsClosedImmersion.lift I.subschemeι j hlift
  have hj₀ : j₀ ≫ I.subschemeι = j := IsClosedImmersion.lift_fac _ _ _
  have hirr : IrreducibleSpace I.subscheme := by
    apply Stacks.Chow.irreducibleSpace_subscheme_of_isIrreducible
    simp only [I, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_closure]
    have := (IrreducibleSpace.isIrreducible_univ Y').image j j.continuous.continuousOn
    rw [Set.image_univ] at this
    exact this.closure
  have hred : IsReduced I.subscheme := by infer_instance
  have hint : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsOpenImmersion (j₀ ≫ I.subschemeι) := by rw [hj₀]; infer_instance
  refine ⟨I.subscheme, hint, j₀, I.subschemeι ≫ π', isOpenImmersion_of_comp_closedImmersion j₀ I.subschemeι,
    inferInstance, by rw [← Category.assoc, hj₀]⟩

end KLOS.Split.L6

end
