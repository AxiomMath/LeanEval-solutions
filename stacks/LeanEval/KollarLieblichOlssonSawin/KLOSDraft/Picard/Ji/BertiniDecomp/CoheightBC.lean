module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Order.KrullDimension
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic

set_option maxSynthPendingDepth 3

/-!
# Coheight is preserved along flat integral morphisms

For an integral flat morphism `g : X ⟶ Y` (incomparability + going down) the coheight (codimension)
of a point `a : X` equals that of `g a`.  Applied to `ℙᵐ_K → ℙᵐ_k` for `K/k` algebraic.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits

universe u

namespace KLOS

/-- **Incomparability** for integral morphisms of schemes. -/
theorem eq_of_specializes_of_map_eq {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIntegralHom g] {a b : X}
    (hab : a ⤳ b) (h : g a = g b) : a = b := by
  obtain ⟨V, hV, hbV, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := g b) (U := ⊤) (TopologicalSpace.Opens.mem_top _)
  have hU : IsAffineOpen (g ⁻¹ᵁ V) := IsAffineHom.isAffine_preimage V hV
  have hbU : b ∈ g ⁻¹ᵁ V := hbV
  have haU : a ∈ g ⁻¹ᵁ V := by show g a ∈ V; rwa [h]
  have hint : (g.appLE V (g ⁻¹ᵁ V) le_rfl).hom.IsIntegral := by
    have := g.isIntegral_app V hV
    rwa [Scheme.Hom.app_eq_appLE] at this
  algebraize [(g.appLE V (g ⁻¹ᵁ V) le_rfl).hom]
  set pa := hU.primeIdealOf ⟨a, haU⟩
  set pb := hU.primeIdealOf ⟨b, hbU⟩
  have hspec : pa ⤳ pb := by
    have : (⟨a, haU⟩ : (g ⁻¹ᵁ V : Set X)) ⤳ ⟨b, hbU⟩ :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp hab
    exact this.map hU.isoSpec.hom.continuous
  have hle : pa.asIdeal ≤ pb.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hspec
  have hc : pa.asIdeal.comap (algebraMap Γ(Y, V) Γ(X, g ⁻¹ᵁ V)) = pb.asIdeal.comap (algebraMap Γ(Y, V) Γ(X, g ⁻¹ᵁ V)) := by
    have ha := IsAffineOpen.comap_primeIdealOf_appLE (f := g) (x := a) V hV (g ⁻¹ᵁ V) hU le_rfl haU
    have hb := IsAffineOpen.comap_primeIdealOf_appLE (f := g) (x := b) V hV (g ⁻¹ᵁ V) hU le_rfl hbU
    have : hV.primeIdealOf ⟨g a, haU⟩ = hV.primeIdealOf ⟨g b, hbU⟩ := by
      congr 1; exact Subtype.ext h
    have := ha.trans (this.trans hb.symm)
    exact congr($(this).1)
  by_contra hne
  have hpa : pa.asIdeal ≠ pb.asIdeal := fun he =>
    hne (by
      have : pa = pb := PrimeSpectrum.ext he
      have := (hU.isoSpec.hom.homeomorph.injective (a₁ := ⟨a, haU⟩) (a₂ := ⟨b, hbU⟩) this)
      exact congrArg Subtype.val this)
  have := Ideal.IsIntegral.comap_lt_comap (R := Γ(Y, V)) (A := Γ(X, g ⁻¹ᵁ V))
    (lt_of_le_of_ne hle hpa)
  exact this.ne hc

/-- **Coheight is preserved** by a flat integral morphism (going-down + incomparability). -/
theorem coheight_map_eq {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIntegralHom g] [Flat g] (a : X) :
    coheight (g a) = coheight a := by
  have hmono : StrictMono g := by
    intro u v huv
    have h1 : g v ⤳ g u := huv.le.map g.continuous
    refine lt_of_le_not_ge h1 fun h2 => ?_
    have h2' : g u ⤳ g v := h2
    have : g u = g v := (h2'.antisymm h1).eq
    have := eq_of_specializes_of_map_eq g (a := v) (b := u) huv.le this.symm
    exact huv.ne this.symm
  exact (Order.coheight_eq_of_strictMono g hmono (fun a b hab => by
    obtain ⟨a', ha', hb⟩ := Flat.generalizingMap g hab.le
    refine ⟨a', lt_of_le_not_ge ha' fun h => hab.ne ?_, hb⟩
    have h3 : g a ⤳ g a' := h.map g.continuous
    rw [hb] at h3
    exact (h3.antisymm hab.le).eq) a).symm

/-- **Codimension-one points lift along `ℙᵐ_K → ℙᵐ_k`** for an algebraic extension `K/k`:
every `y` of coheight `n` has a preimage `y'` of coheight `n`. -/
theorem exists_coheight_preimage_projectiveSpaceOverMap (m : ℕ) {k K : Type u} [Field k] [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K]
    (y : projectiveSpaceOver m (Spec (.of k))) (n : ℕ∞) (hy : coheight y = n) :
    ∃ y' : projectiveSpaceOver m (Spec (.of K)),
      projectiveSpaceOverMap m (Spec.map (CommRingCat.ofHom (algebraMap k K))) y' = y ∧
        coheight y' = n := by
  set g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hP := isPullback_projectiveSpaceOverMap m g
  have hflat : Flat g := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hint : IsIntegralHom g := by
    rw [IsIntegralHom.SpecMap_iff]
    intro x
    exact Algebra.IsIntegral.isIntegral (R := k) x
  have hsurj : Surjective g :=
    ((flat_and_surjective_SpecMap_iff _).mpr (by
      exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2
  haveI : Flat (projectiveSpaceOverMap m g) := MorphismProperty.of_isPullback hP.flip hflat
  haveI : IsIntegralHom (projectiveSpaceOverMap m g) := MorphismProperty.of_isPullback hP.flip hint
  haveI : Surjective (projectiveSpaceOverMap m g) := MorphismProperty.of_isPullback hP.flip hsurj
  obtain ⟨y', hy'⟩ := Surjective.surj (f := projectiveSpaceOverMap m g) y
  exact ⟨y', hy', by rw [← coheight_map_eq (projectiveSpaceOverMap m g), hy', hy]⟩

end KLOS
