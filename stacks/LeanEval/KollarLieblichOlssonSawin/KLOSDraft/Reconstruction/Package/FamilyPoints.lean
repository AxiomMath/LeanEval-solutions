module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiScheme
public import Mathlib.AlgebraicGeometry.Scheme

set_option maxSynthPendingDepth 3

/-!
# Rational points of affine space and its open subschemes

Basic facts on `𝔸ᴺ_κ = Spec κ[x₁..x_N]` in the family argument of the reconstruction package: the
structure morphism, coordinate functions on open subschemes, and the existence of sections
(`κ`-rational points) through any prescribed coordinate tuple `c : Fin N → κ` lying in an open `V`.

## Main results
* `KLOS.Family.affH`, `KLOS.Family.openH` : structure morphisms of `𝔸ᴺ_κ` and of its open subschemes.
* `KLOS.Family.coord`, `KLOS.Family.coordSpec` : the `k`-th coordinate function.
* `KLOS.Family.exists_iso_of_section` : a section `Spec K ⟶ X` of the structure map, with image `x`, is
  `Spec K ≅ Spec κ(x)` over `X`.
* `KLOS.Family.exists_rationalPoint` : a rational point of `V` with given coordinates exists.
* `KLOS.Family.exists_rationalPointSpec` : the same for `𝔸ᴺ_κ` itself.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

variable {κ : Type u} [Field κ] {N : ℕ}

/-- The structure morphism `𝔸ᴺ_κ ⟶ Spec κ`. -/
def affH (κ : Type u) [Field κ] (N : ℕ) :
    Spec (CommRingCat.of (MvPolynomial (Fin N) κ)) ⟶ Spec (.of κ) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : κ →+* MvPolynomial (Fin N) κ))

/-- The structure morphism of an open subscheme of `𝔸ᴺ_κ`. -/
def openH (V : (Spec (CommRingCat.of (MvPolynomial (Fin N) κ))).Opens) :
    (V : Scheme.{u}) ⟶ Spec (.of κ) := V.ι ≫ affH κ N

/-- The `k`-th coordinate function, as a global function on the open subscheme `V`. -/
def coord (V : (Spec (CommRingCat.of (MvPolynomial (Fin N) κ))).Opens) (k : Fin N) :
    Γ((V : Scheme.{u}), ⊤) :=
  V.ι.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin N) κ))).inv (MvPolynomial.X k))

/-- A morphism `j : Spec K ⟶ X` from the spectrum of a field which has a retraction, and whose
image is `x`, factors through `Spec κ(x) ⟶ X` by an isomorphism `Spec K ≅ Spec κ(x)`. -/
theorem exists_iso_of_section {K : Type u} [Field K] {X : Scheme.{u}} (j : Spec (.of K) ⟶ X)
    (h : X ⟶ Spec (.of K)) (hj : j ≫ h = 𝟙 _) (x : X)
    (hx : ∀ p, j p = x) :
    ∃ e : Spec (.of K) ≅ Spec (X.residueField x), e.hom ≫ X.fromSpecResidueField x = j := by
  have hx' := hx (IsLocalRing.closedPoint K)
  subst hx'
  set φ := X.descResidueField (Scheme.stalkClosedPointTo j)
  have h1 : Spec.map φ ≫ X.fromSpecResidueField _ = j :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X j
  set ψ := Spec.preimage (X.fromSpecResidueField (j (IsLocalRing.closedPoint K)) ≫ h)
  have hψ : Spec.map ψ = X.fromSpecResidueField _ ≫ h := Spec.map_preimage _
  have h2 : ψ ≫ φ = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_id, hψ, ← Category.assoc, h1, hj])
  have surj : Function.Surjective φ.hom := fun y =>
    ⟨ψ y, by rw [← CommRingCat.comp_apply, h2]; rfl⟩
  let E : X.residueField _ ≃+* K := RingEquiv.ofBijective φ.hom ⟨φ.hom.injective, surj⟩
  exact ⟨Scheme.Spec.mapIso E.toCommRingCatIso.op, h1⟩

/-- A coordinate function that does not lie in the prime `t` is nonzero in the residue field. -/
theorem fromSpecResidueField_appTop_coord_ne_zero
    (V : (Spec (CommRingCat.of (MvPolynomial (Fin N) κ))).Opens) (t : (V : Scheme.{u})) (k : Fin N)
    (hk : (MvPolynomial.X k : MvPolynomial (Fin N) κ) ∉
      (show PrimeSpectrum (MvPolynomial (Fin N) κ) from t.1).asIdeal) :
    (Scheme.fromSpecResidueField (V : Scheme.{u}) t).appTop (coord V k) ≠ 0 := by
  intro h0
  have key : ∀ p : Spec ((V : Scheme.{u}).residueField t), p ∈
      (Spec _).basicOpen ((Scheme.fromSpecResidueField (V : Scheme.{u}) t).appTop (coord V k)) := by
    intro p
    rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage,
      Scheme.fromSpecResidueField_apply, coord, ← Scheme.preimage_basicOpen_top,
      Scheme.Hom.mem_preimage, basicOpen_eq_of_affine]
    exact hk
  have hpt := key (IsLocalRing.closedPoint _)
  rw [h0, Scheme.basicOpen_zero] at hpt
  exact hpt

/-- Rational points: for `c : Fin N → κ` with `pointOfCoords c ∈ V` there is a section
`j : Spec κ ⟶ V` of `openH V` through that point, with `κ(t) ≅ κ` compatibly, and the coordinate
functions evaluate to `c`. -/
theorem exists_rationalPoint
    (V : (Spec (CommRingCat.of (MvPolynomial (Fin N) κ))).Opens) (c : Fin N → κ)
    (hc : pointOfCoords c ∈ V) :
    ∃ (j : Spec (.of κ) ⟶ (V : Scheme.{u}))
      (e : Spec (.of κ) ≅ Spec ((V : Scheme.{u}).residueField ⟨pointOfCoords c, hc⟩)),
      j ≫ openH V = 𝟙 _ ∧
      e.hom ≫ Scheme.fromSpecResidueField (V : Scheme.{u}) ⟨pointOfCoords c, hc⟩ = j ∧
      ∀ k, j.appTop (coord V k) = (Scheme.ΓSpecIso (.of κ)).inv (c k) := by
  let g : Spec (.of κ) ⟶ Spec (.of (MvPolynomial (Fin N) κ)) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval c))
  have hg : ∀ p, g p = pointOfCoords c := by
    intro p
    have hp : p.asIdeal = ⊥ := (Ideal.eq_bot_or_top _).resolve_right p.isPrime.ne_top
    apply PrimeSpectrum.ext
    show Ideal.comap (MvPolynomial.eval c) p.asIdeal = RingHom.ker (MvPolynomial.eval c)
    rw [hp, RingHom.ker_eq_comap_bot]
  have hrange : Set.range g ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    rw [hg]
    exact hc
  let j := IsOpenImmersion.lift V.ι g hrange
  have hj : j ≫ V.ι = g := IsOpenImmersion.lift_fac _ _ _
  have hsec : j ≫ openH V = 𝟙 _ := by
    rw [openH, ← Category.assoc, hj, affH, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  have hpt : ∀ p, j p = ⟨pointOfCoords c, hc⟩ := by
    intro p
    apply V.ι.isOpenEmbedding.injective
    show (j ≫ V.ι) p = _
    rw [hj, hg]
    rfl
  obtain ⟨e, he⟩ := exists_iso_of_section j (openH V) hsec _ hpt
  refine ⟨j, e, hsec, he, fun k => ?_⟩
  rw [coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hj, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp

/-- The `k`-th coordinate function, as a global function on `𝔸ᴺ_κ`. -/
def coordSpec (k : Fin N) : Γ(Spec (CommRingCat.of (MvPolynomial (Fin N) κ)), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin N) κ))).inv (MvPolynomial.X k)

/-- A coordinate function that does not lie in the prime `t` is nonzero in the residue field. -/
theorem fromSpecResidueField_appTop_coordSpec_ne_zero
    (t : Spec (CommRingCat.of (MvPolynomial (Fin N) κ))) (k : Fin N)
    (hk : (MvPolynomial.X k : MvPolynomial (Fin N) κ) ∉
      (show PrimeSpectrum (MvPolynomial (Fin N) κ) from t).asIdeal) :
    (Scheme.fromSpecResidueField (Spec (CommRingCat.of (MvPolynomial (Fin N) κ))) t).appTop
      (coordSpec k) ≠ 0 := by
  intro h0
  have key : ∀ p : Spec ((Spec (CommRingCat.of (MvPolynomial (Fin N) κ))).residueField t),
      p ∈ (Spec _).basicOpen ((Scheme.fromSpecResidueField _ t).appTop (coordSpec k)) := by
    intro p
    rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage,
      Scheme.fromSpecResidueField_apply, coordSpec, basicOpen_eq_of_affine]
    exact hk
  have hpt := key (IsLocalRing.closedPoint _)
  rw [h0, Scheme.basicOpen_zero] at hpt
  exact hpt

/-- Rational points of `𝔸ᴺ_κ`: for `c : Fin N → κ` there is a section `j : Spec κ ⟶ 𝔸ᴺ_κ` of
`affH κ N` through `pointOfCoords c`, with `κ(t) ≅ κ` compatibly, and the coordinate functions
evaluate to `c`. -/
theorem exists_rationalPointSpec (c : Fin N → κ) :
    ∃ (j : Spec (.of κ) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin N) κ)))
      (e : Spec (.of κ) ≅
        Spec ((Spec (CommRingCat.of (MvPolynomial (Fin N) κ))).residueField (pointOfCoords c))),
      j ≫ affH κ N = 𝟙 _ ∧
      e.hom ≫ Scheme.fromSpecResidueField (Spec (CommRingCat.of (MvPolynomial (Fin N) κ)))
        (pointOfCoords c) = j ∧
      ∀ k, j.appTop (coordSpec k) = (Scheme.ΓSpecIso (.of κ)).inv (c k) := by
  let j : Spec (.of κ) ⟶ Spec (.of (MvPolynomial (Fin N) κ)) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval c))
  have hpt : ∀ p, j p = pointOfCoords c := by
    intro p
    have hp : p.asIdeal = ⊥ := (Ideal.eq_bot_or_top _).resolve_right p.isPrime.ne_top
    apply PrimeSpectrum.ext
    show Ideal.comap (MvPolynomial.eval c) p.asIdeal = RingHom.ker (MvPolynomial.eval c)
    rw [hp, RingHom.ker_eq_comap_bot]
  have hsec : j ≫ affH κ N = 𝟙 _ := by
    rw [affH, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  obtain ⟨e, he⟩ := exists_iso_of_section j (affH κ N) hsec _ hpt
  refine ⟨j, e, hsec, he, fun k => ?_⟩
  rw [coordSpec, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply]
  simp

end KLOS.Family

end
