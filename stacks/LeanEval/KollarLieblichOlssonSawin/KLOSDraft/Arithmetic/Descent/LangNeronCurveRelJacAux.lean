module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.Basic

set_option maxSynthPendingDepth 3

/-!
# Principal opens inside the image of an open immersion of affine schemes
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Descent

/-- If `Spec Ab ↪ Spec A` is an open immersion with `Ab` nontrivial and `A` a domain, a nonzero
principal open `D(g)` lies in its image, i.e. `A → A_g` factors through `r : Ab → A_g`. -/
theorem exists_away_factor {A Ab : Type u} [CommRing A] [IsDomain A] [CommRing Ab] [Nontrivial Ab]
    (a : A →+* Ab) (ha : IsOpenImmersion (Spec.map (CommRingCat.ofHom a))) :
    ∃ (g : A) (_ : g ≠ 0) (r : Ab →+* Localization.Away g),
      r.comp a = algebraMap A (Localization.Away g) ∧
        IsOpenImmersion (Spec.map (CommRingCat.ofHom r)) := by
  classical
  let f := Spec.map (CommRingCat.ofHom a)
  have hO : IsOpen (Set.range f) := f.isOpenEmbedding.isOpen_range
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum Ab) := inferInstance
  let q : PrimeSpectrum A := PrimeSpectrum.comap a p
  let η : PrimeSpectrum A := ⟨⊥, inferInstance⟩
  have hη : η ∈ Set.range f := by
    have : η ⤳ q := (PrimeSpectrum.le_iff_specializes η q).1 bot_le
    exact hO.stableUnderGeneralization this ⟨p, rfl⟩
  obtain ⟨v, ⟨g, rfl⟩, hηg, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hη hO
  have hg : g ≠ 0 := by
    intro h0
    subst h0
    simp [η] at hηg
  let loc : Spec (CommRingCat.of (Localization.Away g)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))
  haveI : IsOpenImmersion loc := IsOpenImmersion.of_isLocalization g
  have hr : Set.range loc = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  have hrange : Set.range loc ⊆ Set.range f := hr ▸ hsub
  let l := IsOpenImmersion.lift f loc hrange
  have hl : l ≫ f = loc := IsOpenImmersion.lift_fac f loc hrange
  obtain ⟨r, hr'⟩ := Spec.map_surjective l
  refine ⟨g, hg, r.hom, ?_, ?_⟩
  · have : Spec.map r ≫ f = loc := hr' ▸ hl
    have h2 : Spec.map (CommRingCat.ofHom a ≫ r) =
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) := by
      rw [Spec.map_comp]; exact this
    exact congrArg (fun φ => φ.hom) (Spec.map_injective h2)
  · have : IsOpenImmersion (Spec.map r) := hr' ▸ (inferInstance : IsOpenImmersion l)
    exact this

/-- **An open immersion `Ab → A_g` over `A → Ab` is the localisation at `a g`.**  If `a : A → Ab`
and `r : Ab → A_g` are open immersions of affine schemes with `r ∘ a = (A → A_g)`, then `A_g` is the
localisation of `Ab` at `a g` (both `Spec A_g → Spec Ab` and `Spec Ab_{a g} → Spec Ab` are open
immersions with the same image, `a⁻¹ D(g)`). -/
theorem isLocalization_away_of_openImmersion {A Ab : Type u} [CommRing A] [CommRing Ab]
    (a : A →+* Ab) (ha : IsOpenImmersion (Spec.map (CommRingCat.ofHom a))) (g : A)
    (r : Ab →+* Localization.Away g) (hra : r.comp a = algebraMap A (Localization.Away g))
    (hr : IsOpenImmersion (Spec.map (CommRingCat.ofHom r))) :
    letI : Algebra Ab (Localization.Away g) := r.toAlgebra
    IsLocalization.Away (a g) (Localization.Away g) := by
  letI : Algebra Ab (Localization.Away g) := r.toAlgebra
  set s := a g with hs
  let B := Localization.Away g
  let Bs := Localization.Away s
  let ιs : Spec (CommRingCat.of Bs) ⟶ Spec (CommRingCat.of Ab) :=
    Spec.map (CommRingCat.ofHom (algebraMap Ab Bs))
  let ρ : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of Ab) :=
    Spec.map (CommRingCat.ofHom r)
  let f : Spec (CommRingCat.of Ab) ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom a)
  haveI : IsOpenImmersion ιs := IsOpenImmersion.of_isLocalization s
  haveI : IsOpenImmersion ρ := hr
  haveI : IsOpenImmersion f := ha
  have hρf : ρ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    rw [← hra]; simp only [ρ, f]; rw [← Spec.map_comp]; rfl
  have hrangeιs : Set.range ιs = (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Ab)) :=
    PrimeSpectrum.localization_away_comap_range Bs s
  have hrangeB : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A B))) =
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range B g
  have hinj : Function.Injective f := f.isOpenEmbedding.injective
  have hb : ∀ p : PrimeSpectrum Ab, p ∈ Set.range ρ ↔ p ∈ Set.range ιs := by
    intro p
    rw [hrangeιs]
    constructor
    · rintro ⟨y, rfl⟩
      have : f (ρ y) ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
        ⟨y, by rw [← hρf]; rfl⟩
      rw [hrangeB] at this
      show s ∉ (ρ y).asIdeal
      exact this
    · intro hp
      have : f p ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
        rw [hrangeB]; exact hp
      obtain ⟨y, hy⟩ := this
      refine ⟨y, hinj ?_⟩
      rw [← hy, ← hρf]; rfl
  have hsub1 : Set.range ρ ⊆ Set.range ιs := fun p hp => (hb p).1 hp
  have hsub2 : Set.range ιs ⊆ Set.range ρ := fun p hp => (hb p).2 hp
  let m : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of Bs) := IsOpenImmersion.lift ιs ρ hsub1
  have hm : m ≫ ιs = ρ := IsOpenImmersion.lift_fac ιs ρ hsub1
  haveI : IsOpenImmersion m := by
    haveI : IsOpenImmersion (m ≫ ιs) := hm ▸ (inferInstance : IsOpenImmersion ρ)
    exact IsOpenImmersion.of_comp m ιs
  have hmsurj : Function.Surjective m := by
    intro y
    obtain ⟨x, hx⟩ := hsub2 ⟨y, rfl⟩
    refine ⟨x, ?_⟩
    apply ιs.isOpenEmbedding.injective
    rw [← hx]
    exact congrArg (fun φ => φ x) (congrArg (fun φ => (φ.base : _ → _)) hm) |>.symm ▸ rfl
  haveI : IsIso m := (isIso_iff_isOpenImmersion_and_surjective m).2 ⟨inferInstance,
    (surjective_iff m).2 hmsurj⟩
  obtain ⟨t, ht⟩ := Spec.map_surjective m
  haveI : IsIso (Scheme.Spec.map t.op) := by
    have : IsIso (Spec.map t) := ht ▸ inferInstance
    exact this
  haveI : IsIso t.op := isIso_of_reflects_iso t.op Scheme.Spec
  haveI : IsIso t := isIso_of_op t
  let e : Bs ≃+* B := (asIso t).commRingCatIsoToRingEquiv
  have hcomp : e.toRingHom.comp (algebraMap Ab Bs) = r := by
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap Ab Bs) ≫ t) =
        Spec.map (CommRingCat.ofHom r) := by
      rw [Spec.map_comp, ht]; exact hm
    exact congrArg (fun φ => φ.hom) (Spec.map_injective h2)
  have hT0 : IsLocalization.Away s Bs := inferInstance
  have := (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers s) e).mp hT0
  rw [hcomp] at this
  exact this

end KLOS.Descent

end
