module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneVal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PnIso

set_option maxSynthPendingDepth 3

/-!
# A closed immersion `X → ℙ^{n-1}_K` seen from the function field of `X`

For `ι : X ⟶ Proj K[x₀..x_{n-1}]` a closed immersion with `X` integral, every point `y : X` gives
a homogeneous prime `pt ι y ⊆ K[x₀..x_{n-1}]`, and the generic point of `X` gives `P = pt ι η`
(the ideal of `X`). A quotient `F/G` of forms of the same degree with `G ∉ P` is a rational
function `quot ι F G ∈ K(X)`, and:

* `quot` is the evident ring homomorphism on `K[x]_{(P)}` (`quot_mul`, `quot_cancel`, …);
* `quot ι F G` lies in the local ring `loc y` as soon as `G ∉ pt ι y`, and is a unit there iff
  `F ∉ pt ι y` (`quot_mem_loc`, `inv_quot_mem_loc_iff`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Ji.V2

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {K : Type u} [Field K] {n : ℕ}
  (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) K))

/-- The homogeneous prime ideal of `K[x]` corresponding to `ι y`. -/
def pt (y : X) : Ideal (MvPolynomial (Fin n) K) :=
  (ι.base y).asHomogeneousIdeal.toIdeal

instance isPrime_pt (y : X) : (pt ι y).IsPrime := (ι.base y).isPrime

instance isPrime_base (y : X) : (ι.base y).asHomogeneousIdeal.toIdeal.IsPrime :=
  ProjectiveSpectrum.isPrime (ι.base y)

/-- The homogeneous localization of `K[x₀..x_{n-1}]` at the point `ι y`. -/
abbrev locAt (y : X) : Type u :=
  HomogeneousLocalization.AtPrime (MvPolynomial.homogeneousSubmodule (Fin n) K)
    (ι.base y).asHomogeneousIdeal.toIdeal

/-- The map `K[x]_{(ι y)} ≅ 𝒪_{ℙ, ι y} → 𝒪_{X,y}`. -/
def stalkHom (y : X) : locAt ι y →+* X.presheaf.stalk y :=
  ((Proj.stalkIso (MvPolynomial.homogeneousSubmodule (Fin n) K) (ι.base y)).inv ≫
    ι.stalkMap y).hom

/-- `F / G` as an element of the homogeneous localization at `ι y`. -/
def frac {m : ℕ} (F G : MvPolynomial (Fin n) K) (hF : F.IsHomogeneous m)
    (hG : G.IsHomogeneous m) (y : X) (hy : G ∉ pt ι y) : locAt ι y :=
  HomogeneousLocalization.mk ⟨m, ⟨F, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hF⟩,
    ⟨G, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hG⟩, hy⟩

/-- `F / G`, for forms `F, G` of the same degree `m` with `G` not vanishing on `X`, as a rational
function on `X`. -/
def quot {m : ℕ} (F G : MvPolynomial (Fin n) K) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) : X.functionField :=
  stalkHom ι (genericPoint X) (frac ι F G hF hG _ hGP)


/-- The generic point specializes: `pt` at the generic point is contained in every `pt`. -/
theorem pt_generic_le' {ι' : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)} {y : X} :
    pt ι' (genericPoint X) ≤ pt ι' y := by
  have h' : ι'.base (genericPoint X) ⤳ ι'.base y :=
    (genericPoint_specializes y).map ι'.base.hom.continuous
  rw [specializes_iff_mem_closure] at h'
  exact ((ProjectiveSpectrum.le_iff_mem_closure _ _ _).2 h')

section aux

variable {ι} {m : ℕ} {F G : MvPolynomial (Fin n) K}

instance isLocalHom_stalkHom (y : X) : IsLocalHom (stalkHom ι y) := by
  unfold stalkHom
  rw [CommRingCat.hom_comp]
  have : IsLocalHom (Proj.stalkIso (MvPolynomial.homogeneousSubmodule (Fin n) K)
    (ι.base y)).inv.hom := isLocalHom_of_isIso _
  infer_instance

theorem val_frac (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m) (y : X) (hy : G ∉ pt ι y) :
    (frac ι F G hF hG y hy).val = Localization.mk F ⟨G, hy⟩ := by
  simp [frac, HomogeneousLocalization.val_mk]

theorem isUnit_frac_iff (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m) (y : X)
    (hy : G ∉ pt ι y) : IsUnit (frac ι F G hF hG y hy) ↔ F ∉ pt ι y := by
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val, val_frac, Localization.mk_eq_mk',
    IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

/-- The section `F / G` of `𝒪_ℙ` over `D₊(G)`. -/
def sec (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m) :
    Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin n) K),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin n) K) G) :=
  Proj.awayToSection _ G (HomogeneousLocalization.mk
    ⟨m, ⟨F, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hF⟩,
      ⟨G, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hG⟩, Submonoid.mem_powers G⟩)

theorem stalkHom_frac (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m) (y : X)
    (hy : G ∉ pt ι y) :
    stalkHom ι y (frac ι F G hF hG y hy) =
      X.presheaf.germ (ι ⁻¹ᵁ Proj.basicOpen _ G) y hy (ι.app _ (sec hF hG)) := by
  have := ConcreteCategory.congr_hom (ProjectiveSpectrum.Proj.awayToSection_germ
    (MvPolynomial.homogeneousSubmodule (Fin n) K) G (ι.base y) hy)
    (HomogeneousLocalization.mk
    ⟨m, ⟨F, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hF⟩,
      ⟨G, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hG⟩, Submonoid.mem_powers G⟩)
  have h2 : (Proj.stalkIso _ (ι.base y)).inv (frac ι F G hF hG y hy) =
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)).presheaf.germ
        (Proj.basicOpen _ G) (ι.base y) hy (sec hF hG) := this.symm
  simp only [stalkHom, CommRingCat.hom_comp, RingHom.comp_apply, h2]
  exact Scheme.Hom.germ_stalkMap_apply ..

theorem algebraMap_germ {U : X.Opens} {y : X} (hy : y ∈ U) (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy s) =
      X.presheaf.germ U (genericPoint X)
        (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩) s := by
  simp [RingHom.algebraMap_toAlgebra, ← ConcreteCategory.comp_apply]

theorem algebraMap_stalk_injective_hyp (y : X) :
    Function.Injective (algebraMap (X.presheaf.stalk y) X.functionField) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨U, hy, s, rfl⟩ := X.presheaf.germ_exist a
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩
  rw [algebraMap_germ, ← map_zero (X.presheaf.germ U (genericPoint X) hη).hom] at ha
  rw [germ_injective_of_isIntegral X _ hη ha, map_zero]

theorem algebraMap_stalkHom_frac (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) (y : X) (hy : G ∉ pt ι y) :
    algebraMap (X.presheaf.stalk y) X.functionField (stalkHom ι y (frac ι F G hF hG y hy)) =
      quot ι F G hF hG hGP := by
  rw [quot, stalkHom_frac, stalkHom_frac]
  erw [algebraMap_germ]

end aux

section quot

variable {ι} {m m' : ℕ} {F G H F' G' : MvPolynomial (Fin n) K}

theorem quot_mul (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m) (hF' : F'.IsHomogeneous m')
    (hG' : G'.IsHomogeneous m') (hGP : G ∉ pt ι (genericPoint X)) (hGP' : G' ∉ pt ι (genericPoint X)) :
    quot ι F G hF hG hGP * quot ι F' G' hF' hG' hGP' =
      quot ι (F * F') (G * G') (hF.mul hF') (hG.mul hG')
        (fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hGP hGP') := by
  rw [quot, quot, quot, ← map_mul]
  congr 1

theorem quot_add (hF : F.IsHomogeneous m) (hF' : F'.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) :
    quot ι F G hF hG hGP + quot ι F' G hF' hG hGP = quot ι (F + F') G (hF.add hF') hG hGP := by
  rw [quot, quot, quot, ← map_add]
  congr 1
  ext
  simp only [HomogeneousLocalization.val_add, val_frac, Localization.add_mk_self]

theorem quot_self (hG : G.IsHomogeneous m) (hGP : G ∉ pt ι (genericPoint X)) :
    quot ι G G hG hG hGP = 1 := by
  rw [quot, ← map_one (stalkHom ι (genericPoint X))]
  congr 1
  ext
  simp only [HomogeneousLocalization.val_one, val_frac]
  exact Localization.mk_self ⟨G, hGP⟩

theorem quot_cancel (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m) (hH : H.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) (hHP : H ∉ pt ι (genericPoint X)) :
    quot ι F G hF hG hGP * quot ι G H hG hH hHP = quot ι F H hF hH hHP := by
  rw [quot_mul, quot, quot]
  congr 1
  ext
  simp only [val_frac]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]; ring⟩

theorem quot_eq_zero_iff (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) :
    quot ι F G hF hG hGP = 0 ↔ F ∈ pt ι (genericPoint X) := by
  rw [← not_iff_not, ← ne_eq, ← isUnit_iff_ne_zero, quot, isUnit_map_iff, isUnit_frac_iff]

theorem quot_pow (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) (k : ℕ) :
    quot ι F G hF hG hGP ^ k = quot ι (F ^ k) (G ^ k) (hF.pow k) (hG.pow k)
      (fun h => hGP (Ideal.IsPrime.mem_of_pow_mem inferInstance k h)) := by
  rw [quot, quot, ← map_pow]
  congr 1
  ext
  simp only [HomogeneousLocalization.val_pow, val_frac, Localization.mk_pow]
  rfl

/-- The rational function `F/G` has no pole at `y` if `G` does not vanish at `y`. -/
theorem quot_mem_loc (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) (y : X) (hy : G ∉ pt ι y) :
    quot ι F G hF hG hGP ∈ loc y := by
  exact ⟨stalkHom ι y (frac ι F G hF hG y hy), algebraMap_stalkHom_frac hF hG hGP y hy⟩

/-- `F/G` is a unit at `y` iff `F` does not vanish at `y` (for `F` not vanishing on `X`). -/
theorem inv_quot_mem_loc_iff (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) (hFP : F ∉ pt ι (genericPoint X)) (y : X)
    (hy : G ∉ pt ι y) : (quot ι F G hF hG hGP)⁻¹ ∈ loc y ↔ F ∉ pt ι y := by
  constructor
  · rintro ⟨b, hb⟩ hFy
    have hq0 : quot ι F G hF hG hGP ≠ 0 := fun h => hFP ((quot_eq_zero_iff hF hG hGP).1 h)
    have h1 : algebraMap (X.presheaf.stalk y) X.functionField
        (stalkHom ι y (frac ι F G hF hG y hy) * b) = 1 := by
      rw [map_mul, algebraMap_stalkHom_frac hF hG hGP, hb, mul_inv_cancel₀ hq0]
    have h2 := algebraMap_stalk_injective_hyp y (h1.trans (map_one _).symm)
    exact (isUnit_frac_iff hF hG y hy).1
      ((isUnit_map_iff (stalkHom ι y) _).1 (IsUnit.of_mul_eq_one _ h2)) hFy
  · intro hFy
    have : (quot ι F G hF hG hGP)⁻¹ = quot ι G F hG hF hFP :=
      inv_eq_of_mul_eq_one_right (by rw [quot_cancel, quot_self])
    rw [this]
    exact quot_mem_loc hG hF hFP y hFy

end quot


section ordLemmas

variable {ι} {m : ℕ} {F G : MvPolynomial (Fin n) K}

/-- `ord_y (F/G) = 0` at a codimension-one point where neither `F` nor `G` vanishes. -/
theorem ord_quot_eq_zero (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) (y : X) (hy : coheight y = 1) (hGy : G ∉ pt ι y)
    (hFy : F ∉ pt ι y) : X.ord (quot ι F G hF hG hGP) y = 0 := by
  refine ord_eq_zero_of_isUnitAt ⟨quot_mem_loc hF hG hGP y hGy, ?_⟩
  rw [inv_quot_mem_loc_iff hF hG hGP (fun h => hFy (pt_generic_le' h)) y hGy]
  exact hFy

/-- `ord_y (F/G) ≥ 0` at a codimension-one point where `G` does not vanish. -/
theorem ord_quot_nonneg (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) (y : X) (hy : coheight y = 1) (hGy : G ∉ pt ι y) :
    0 ≤ X.ord (quot ι F G hF hG hGP) y :=
  ord_nonneg_of_mem_loc hy (quot_mem_loc hF hG hGP y hGy)

/-- `ord_y (F/G) ≠ 0` at a codimension-one point where `F` vanishes, `G` does not, and `F` does
not vanish at the generic point. -/
theorem ord_quot_ne_zero (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) (hFP : F ∉ pt ι (genericPoint X)) (y : X)
    (hy : coheight y = 1) (hGy : G ∉ pt ι y) (hFy : F ∈ pt ι y) :
    X.ord (quot ι F G hF hG hGP) y ≠ 0 := by
  intro h0
  have hq0 : quot ι F G hF hG hGP ≠ 0 := fun h => hFP ((quot_eq_zero_iff hF hG hGP).1 h)
  have := (ord_eq_zero_iff_isUnitAt hy (quot_mem_loc hF hG hGP y hGy) hq0).1 h0
  exact ((inv_quot_mem_loc_iff hF hG hGP hFP y hGy).1 this.2) hFy

end ordLemmas

end KLOS.Ji.V2

end
