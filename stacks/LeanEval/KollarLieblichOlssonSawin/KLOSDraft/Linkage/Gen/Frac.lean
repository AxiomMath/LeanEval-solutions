module

public import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.Basic

set_option maxSynthPendingDepth 3

/-!
# Stalks of a scheme with an immersion to projective space are fractions of the ratio functions

If `φ_{(L, s)} : X ⟶ ℙⁿ_k` is surjective on stalks, then at `x ∈ X_{sᵢ}` every element of
`𝒪_{X,x}` is a quotient `p(g)/q(g)` of polynomial expressions in the germs of the ratios
`g_j = s_j/sᵢ` (over `k`), with the denominator a unit.  (Variant of the proof of
`Stacks.ImmersionEvaluationSurjective.span_germ_ratio_sub_eq_maximalIdeal` for a non-rational
point.)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.ModuleStalk Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.ImmersionEvaluationSurjective

universe u

namespace KLOS.Gen

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n : ℕ} {X : Scheme.{u}} {L : X.Modules}
  [Stacks.Ample.IsInvertibleModule X L] (s : Fin (n + 1) → Γ(L, ⊤))
  (hs : GeneratesStalks s) (f : X ⟶ Spec (CommRingCat.of k))

theorem exists_frac_of_surjectiveOnStalks
    (hφ : SurjectiveOnStalks (toPolynomialModel s hs f))
    {x : X} {i : Fin (n + 1)} (hx : x ∈ nvCover s i) (a : X.presheaf.stalk x) :
    ∃ p q : MvPolynomial {j : Fin (n + 1) // j ≠ i} k,
      IsUnit (MvPolynomial.eval₂Hom (baseGerm f x)
        (fun j => (X.presheaf.germ (nvCover s i) x hx).hom (ratio s i j.1)) q) ∧
      a * MvPolynomial.eval₂Hom (baseGerm f x)
        (fun j => (X.presheaf.germ (nvCover s i) x hx).hom (ratio s i j.1)) q =
      MvPolynomial.eval₂Hom (baseGerm f x)
        (fun j => (X.presheaf.germ (nvCover s i) x hx).hom (ratio s i j.1)) p := by
  have e : nvCover s i ≤ toPolynomialModel s hs f ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i) :=
    nvCover_le_preimage_basicOpen_toPolynomialModel s hs f i
  have hWaff : IsAffineOpen
      (AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) :=
    AlgebraicGeometry.Proj.isAffineOpen_basicOpen _ _ (X_mem_one k n i) Nat.one_pos
  have hφx : toPolynomialModel s hs f x ∈
      AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i) := e hx
  let cs : MvPolynomial {j : Fin (n + 1) // j ≠ i} k →+*
      Γ(AlgebraicGeometry.Proj (polyGrading k n),
        AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) :=
    (AlgebraicGeometry.Proj.awayToSection (polyGrading k n) (MvPolynomial.X i)).hom.comp
      (chartHom k n i)
  have hiso : IsIso (AlgebraicGeometry.Proj.awayToSection (polyGrading k n)
      (MvPolynomial.X i)) :=
    (AlgebraicGeometry.Proj.basicOpenIsoAway (polyGrading k n) (MvPolynomial.X i)
      (X_mem_one k n i) Nat.one_pos).isIso_hom
  have hcs : Function.Surjective cs :=
    (CategoryTheory.ConcreteCategory.bijective_of_isIso
      (AlgebraicGeometry.Proj.awayToSection (polyGrading k n) (MvPolynomial.X i))).2.comp
      (chartHom_surjective k n i)
  -- evaluation of a polynomial = germ of its pullback
  have hkey : ∀ r : MvPolynomial {j : Fin (n + 1) // j ≠ i} k,
      (X.presheaf.germ (nvCover s i) x hx).hom
        ((toPolynomialModel s hs f).appLE _ (nvCover s i) e (cs r)) =
      MvPolynomial.eval₂Hom (baseGerm f x)
        (fun j => (X.presheaf.germ (nvCover s i) x hx).hom (ratio s i j.1)) r := by
    intro r
    have h1 : (toPolynomialModel s hs f).appLE _ (nvCover s i) e (cs r) =
        chartPullback s hs f i r := rfl
    rw [h1, chartPullback_eq s hs f i]
    have h2 := MvPolynomial.comp_eval₂Hom (chartBaseHom s f i)
      (fun j : {j : Fin (n + 1) // j ≠ i} => ratio s i j.1)
      (X.presheaf.germ (nvCover s i) x hx).hom
    rw [show (X.presheaf.germ (nvCover s i) x hx).hom.comp (chartBaseHom s f i) = baseGerm f x from
      RingHom.ext (germ_chartBaseHom s f i hx)] at h2
    exact RingHom.congr_fun h2 r
  letI : Algebra Γ(AlgebraicGeometry.Proj (polyGrading k n),
        AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i))
      ((AlgebraicGeometry.Proj (polyGrading k n)).presheaf.stalk (toPolynomialModel s hs f x)) :=
    TopCat.Presheaf.algebra_section_stalk _ ⟨_, hφx⟩
  have hloc : IsLocalization.AtPrime
      ((AlgebraicGeometry.Proj (polyGrading k n)).presheaf.stalk (toPolynomialModel s hs f x))
      (hWaff.primeIdealOf ⟨_, hφx⟩).asIdeal := hWaff.isLocalization_stalk ⟨_, hφx⟩
  obtain ⟨w, hw⟩ := hφ.stalkMap_surjective x a
  obtain ⟨⟨b, d⟩, hbd⟩ := IsLocalization.surj (hWaff.primeIdealOf ⟨_, hφx⟩).asIdeal.primeCompl w
  have hψ : ∀ c : Γ(AlgebraicGeometry.Proj (polyGrading k n),
        AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)),
      ((toPolynomialModel s hs f).stalkMap x).hom (algebraMap _ _ c) =
        (X.presheaf.germ (nvCover s i) x hx).hom
          ((toPolynomialModel s hs f).appLE _ (nvCover s i) e c) := fun c =>
    (germ_appLE (toPolynomialModel s hs f) e x hx hφx c).symm
  obtain ⟨p, hp⟩ := hcs b
  obtain ⟨q, hq⟩ := hcs (d : _)
  have hbd' := congrArg ((toPolynomialModel s hs f).stalkMap x).hom hbd
  rw [map_mul, hw, hψ, hψ, ← hp, ← hq, hkey, hkey] at hbd'
  refine ⟨p, q, ?_, hbd'⟩
  rw [← hkey, hq, ← hψ]
  exact (IsLocalization.map_units _ d).map _

end KLOS.Gen

end
