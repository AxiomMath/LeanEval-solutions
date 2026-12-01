module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorus

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Lifts of a geometric point along a quadratic cover

For a quadratic cover `coverHom G : Spec A[Y]/(Y² - G) ⟶ Spec A` with `2` and `G` units, the lifts
of a geometric point `x : Spec Ω ⟶ Spec A` (`Ω` a field) are exactly a lift `z` and `z ≫ σ`,
where `σ` is the deck involution `Y ↦ -Y`, and these two are distinct.  We then specialize to the
cover `ρ : y² = ∏ xᵢ` of the coordinate torus: the lifts of `x` are `y ≫ q` and `y ≫ q ≫ σ`
for any lift `y` of `x` along the squaring map.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace ChowlaDraft.QuadraticCover

section General

variable {A : Type u} [CommRing A] {G : A}

/-- The deck involution `Y ↦ -Y` of the quadratic cover, as a morphism of schemes. -/
abbrev coverSigma (G : A) : Spec (.of (Ring G)) ⟶ Spec (.of (Ring G)) :=
  Spec.map (CommRingCat.ofHom (signAut (G := G) 1).toRingHom)

lemma coverSigma_comp_cover : coverSigma G ≫ coverHom G = coverHom G := by
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  exact (signAut (G := G) 1).commutes a

/-- The deck involution is an involution. -/
lemma coverSigma_comp_self : coverSigma G ≫ coverSigma G = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  have h := congrArg (fun φ : Ring G →ₐ[A] Ring G => φ a)
    (signAut_add (G := G) 1 1)
  simp only [show (1 + 1 : ZMod 2) = 0 from rfl, signAut_zero, AlgHom.comp_apply,
    AlgHom.id_apply] at h
  exact h.symm

/-- **Lifts along a quadratic cover.** Over a field `Ω`, if `2` and `G` are units, any two lifts
`z, z'` of the same point of `Spec A` to the cover differ by the deck involution or are equal. -/
theorem eq_or_eq_comp_sigma_of_comp_cover_eq {Ω : Type u} [Field Ω]
    (h2 : IsUnit (2 : A)) (z z' : Spec (.of Ω) ⟶ Spec (.of (Ring G)))
    (h : z ≫ coverHom G = z' ≫ coverHom G) :
    z' = z ∨ z' = z ≫ coverSigma G := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective z
  obtain ⟨f', rfl⟩ := Spec.map_surjective z'
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have hc := congrArg (fun φ => φ.hom) (Spec.map_injective h)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hc
  have hsq : (f'.hom (AdjoinRoot.root (poly G))) ^ 2 = (f.hom (AdjoinRoot.root (poly G))) ^ 2 := by
    rw [← map_pow, ← map_pow, root_sq]
    exact (congrArg (fun φ => φ G) hc).symm
  have hmul : (f'.hom (AdjoinRoot.root (poly G)) - f.hom (AdjoinRoot.root (poly G))) *
      (f'.hom (AdjoinRoot.root (poly G)) + f.hom (AdjoinRoot.root (poly G))) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.1 hmul with h1 | h1
  · left
    congr 1
    refine CommRingCat.hom_ext (AdjoinRoot.ringHom_ext ?_ ?_)
    · exact hc.symm
    · exact sub_eq_zero.1 h1
  · right
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (AdjoinRoot.ringHom_ext ?_ ?_)
    · ext a
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
      have := (signAut (G := G) 1).commutes a
      change f'.hom (algebraMap A (Ring G) a) = f.hom ((signAut (G := G) 1) (algebraMap A (Ring G) a))
      rw [this]
      exact (congrArg (fun φ => φ a) hc).symm
    · simp [signRoot]
      exact eq_neg_of_add_eq_zero_left h1

/-- Over a field `Ω`, with `2` and `G` units, a point of the cover is never fixed by the deck
involution: `z ≠ z ≫ σ`. -/
theorem ne_comp_sigma {Ω : Type u} [Field Ω] (h2 : IsUnit (2 : A)) (hG : IsUnit G)
    (z : Spec (.of Ω) ⟶ Spec (.of (Ring G))) : z ≠ z ≫ coverSigma G := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective z
  intro h
  rw [← Spec.map_comp] at h
  have hc := congrArg (fun φ => φ.hom (AdjoinRoot.root (poly G))) (Spec.map_injective h)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hc
  change f.hom (AdjoinRoot.root (poly G)) = f.hom (signAut (G := G) 1 (AdjoinRoot.root (poly G)))
    at hc
  rw [signAut_root] at hc
  simp only [signRoot, one_ne_zero, if_false, map_neg] at hc
  have h2' : IsUnit (2 : Ω) := by
    have := h2.map (f.hom.comp (algebraMap A (Ring G)))
    rwa [RingHom.comp_apply, map_ofNat, map_ofNat] at this
  have hG' : IsUnit (f.hom (algebraMap A (Ring G) G)) := hG.map (f.hom.comp (algebraMap A (Ring G)))
  have hw : f.hom (AdjoinRoot.root (poly G)) = 0 := by
    have : (2 : Ω) * f.hom (AdjoinRoot.root (poly G)) = 0 := by linear_combination hc
    exact (h2'.mul_right_eq_zero).1 this
  rw [← root_sq, map_pow, hw] at hG'
  simp at hG'

end General

section General'

variable {A : Type u} [CommRing A] {G : A}

/-- General form: given a lift `z` of `x`, the lifts of `x` are exactly `z` and `z ≫ σ`. -/
theorem comp_cover_eq_iff {Ω : Type u} [Field Ω] (h2 : IsUnit (2 : A))
    (z z' : Spec (.of Ω) ⟶ Spec (.of (Ring G))) :
    z' ≫ coverHom G = z ≫ coverHom G ↔ z' = z ∨ z' = z ≫ coverSigma G := by
  refine ⟨fun h => eq_or_eq_comp_sigma_of_comp_cover_eq h2 z z' h.symm, ?_⟩
  rintro (rfl | rfl)
  · rfl
  · rw [Category.assoc, coverSigma_comp_cover]

end General'

end ChowlaDraft.QuadraticCover

namespace ChowlaDraft.Pencil

open QuadraticCover

variable (R : Type u) [CommRing R] (r : ℕ)

/-- The deck involution of the cover `ρ : y² = ∏ xᵢ` is an involution. -/
lemma coordKummerSigma_comp_self : coordKummerSigma R r ≫ coordKummerSigma R r = 𝟙 _ :=
  coverSigma_comp_self

lemma isUnit_coordKummerG : IsUnit (coordKummerG R r) :=
  (isUnit_coordProd R r).map (algebraMap _ _)

variable {R r}

/-- `y ≫ q` is a lift of `x` along `ρ`, when `y` is a lift of `x` along squaring. -/
lemma coordKummerQ_lift {Ω : Type u} [Field Ω] {x y : Spec (.of Ω) ⟶ Spec (.of (coordTorus R r))}
    (hy : y ≫ coordTorusSqHom R r = x) : (y ≫ coordKummerQ R r) ≫ coordKummerCover R r = x := by
  rw [Category.assoc, ← coordKummerQ_comp_cover, hy]

/-- **The two lifts along `ρ`.** For `2` invertible, a point `x` of the torus over a field `Ω`
with a lift `y` along squaring: the lifts of `x` along `ρ` are exactly `y ≫ q` and `y ≫ q ≫ σ`. -/
theorem coordKummer_lifts_iff (h2 : IsUnit (2 : R)) {Ω : Type u} [Field Ω]
    {x y : Spec (.of Ω) ⟶ Spec (.of (coordTorus R r))} (hy : y ≫ coordTorusSqHom R r = x)
    (z : Spec (.of Ω) ⟶ Spec (.of (QuadraticCover.Ring (coordKummerG R r)))) :
    z ≫ coordKummerCover R r = x ↔
      z = y ≫ coordKummerQ R r ∨ z = y ≫ coordKummerQ R r ≫ coordKummerSigma R r := by
  have h2' : IsUnit (2 : coordTorus R r) := by
    have := h2.map (algebraMap R (coordTorus R r))
    rwa [map_ofNat] at this
  have e : x = (y ≫ coordKummerQ R r) ≫ coordKummerCover R r := (coordKummerQ_lift hy).symm
  rw [e, comp_cover_eq_iff h2', Category.assoc]

/-- The two lifts `y ≫ q` and `y ≫ q ≫ σ` are distinct. -/
theorem coordKummer_lifts_ne (h2 : IsUnit (2 : R)) {Ω : Type u} [Field Ω]
    (y : Spec (.of Ω) ⟶ Spec (.of (coordTorus R r))) :
    y ≫ coordKummerQ R r ≠ y ≫ coordKummerQ R r ≫ coordKummerSigma R r := by
  have h2' : IsUnit (2 : coordTorus R r) := by
    have := h2.map (algebraMap R (coordTorus R r))
    rwa [map_ofNat] at this
  rw [← Category.assoc]
  exact ne_comp_sigma h2' (isUnit_coordKummerG R r) _

end ChowlaDraft.Pencil
