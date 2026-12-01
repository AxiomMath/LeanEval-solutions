module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option maxSynthPendingDepth 3

/-!
# Sections of a finite morphism to the spectrum of a field are finite in number
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent

theorem finite_sections_of_isFinite {P : Scheme.{u}} {Ω : Type u} [Field Ω]
    (p : P ⟶ Spec (CommRingCat.of Ω)) [IsFinite p] :
    Finite {s : Spec (CommRingCat.of Ω) ⟶ P // s ≫ p = 𝟙 _} := by
  haveI : IsAffineHom p := inferInstance
  haveI : IsAffine P := isAffine_of_isAffineHom p
  set C := Γ(P, ⊤) with hC
  let e : P ≅ Spec C := P.isoSpec
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.inv ≫ p)
  have hfin : IsFinite (Spec.map φ) := by
    rw [hφ]; infer_instance
  have hφf : φ.hom.Finite := by
    exact (IsFinite.SpecMap_iff φ).mp hfin
  letI : Algebra Ω C := φ.hom.toAlgebra
  haveI : Module.Finite Ω C := hφf
  haveI : Finite (C →ₐ[Ω] Ω) := inferInstance
  have hp : p = e.hom ≫ Spec.map φ := by rw [hφ]; simp
  have key : ∀ s : {s : Spec (CommRingCat.of Ω) ⟶ P // s ≫ p = 𝟙 _},
      ∃ ρ : C →ₐ[Ω] Ω, s.1 ≫ e.hom = Spec.map (CommRingCat.ofHom ρ.toRingHom) := by
    rintro ⟨s0, hs0⟩
    obtain ⟨ρ, hρ⟩ := Spec.map_surjective (s0 ≫ e.hom)
    have hc : φ ≫ ρ = 𝟙 _ := by
      apply Spec.map_injective
      have h1 : s0 ≫ p = Spec.map ρ ≫ Spec.map φ := by
        rw [hp, ← Category.assoc, hρ]
      rw [Spec.map_id, Spec.map_comp, ← h1]
      exact hs0
    refine ⟨{ ρ.hom with commutes' := fun r => ?_ }, ?_⟩
    · have := congrArg (fun g => g.hom r) hc
      exact this
    · exact hρ.symm
  choose ρ hρ using key
  refine Finite.of_injective ρ fun s s' h => ?_
  apply Subtype.ext
  have h1 : s.1 ≫ e.hom = s'.1 ≫ e.hom := by rw [hρ s, hρ s', h]
  exact (cancel_mono e.hom).mp h1

/-- A finite morphism over an open `W` has finitely many `Ω`-points over a point of `W`. -/
theorem finite_points_of_isFinite {U K : Scheme.{u}} (g : K ⟶ U) (W : U.Opens)
    (hg : IsFinite (g ∣_ W)) (Ω : Type u) [Field Ω]
    (u : Spec (CommRingCat.of Ω) ⟶ U) (hu : Set.range u ⊆ (W : Set U)) :
    Finite {z : Spec (CommRingCat.of Ω) ⟶ K // z ≫ g = u} := by
  classical
  set h := g ∣_ W with hh
  obtain ⟨u', hu'⟩ : ∃ u' : Spec (CommRingCat.of Ω) ⟶ (W : Scheme), u' ≫ W.ι = u :=
    ⟨IsOpenImmersion.lift W.ι u (by rwa [Scheme.Opens.range_ι]), IsOpenImmersion.lift_fac _ _ _⟩
  haveI : IsFinite (pullback.snd h u') := inferInstance
  haveI := finite_sections_of_isFinite (pullback.snd h u')
  have hz : ∀ z : {z : Spec (CommRingCat.of Ω) ⟶ K // z ≫ g = u},
      Set.range z.1 ⊆ Set.range (g ⁻¹ᵁ W).ι := by
    intro z x hx
    obtain ⟨y, rfl⟩ := hx
    rw [Scheme.Opens.range_ι]
    show g (z.1 y) ∈ W
    have := congrArg (fun m => m y) z.2
    simp only [Scheme.Hom.comp_apply] at this
    rw [this]
    exact hu ⟨y, rfl⟩
  let z' : ∀ z : {z : Spec (CommRingCat.of Ω) ⟶ K // z ≫ g = u}, Spec (CommRingCat.of Ω) ⟶ (g ⁻¹ᵁ W : Scheme) :=
    fun z => IsOpenImmersion.lift (g ⁻¹ᵁ W).ι z.1 (hz z)
  have hz' : ∀ z, z' z ≫ (g ⁻¹ᵁ W).ι = z.1 := fun z => IsOpenImmersion.lift_fac _ _ _
  have hcond : ∀ z, z' z ≫ h = 𝟙 _ ≫ u' := by
    intro z
    rw [Category.id_comp]
    apply (cancel_mono W.ι).mp
    rw [hu', Category.assoc, hh, morphismRestrict_ι, ← Category.assoc, hz', z.2]
  refine Finite.of_injective (fun z => (⟨pullback.lift (z' z) (𝟙 _) (hcond z) , by rw [pullback.lift_snd]⟩ :
    {s : Spec (CommRingCat.of Ω) ⟶ pullback h u' // s ≫ pullback.snd h u' = 𝟙 _})) ?_
  intro z w hzw
  have := congrArg (fun s => s.1 ≫ pullback.fst h u' ≫ (g ⁻¹ᵁ W).ι) hzw
  simp only [pullback.lift_fst_assoc] at this
  apply Subtype.ext
  rw [← hz' z, ← hz' w]
  exact this

end KLOS.Descent

end
