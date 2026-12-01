module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2Ideal
public import StacksFrontier.AlgebraicGeometry.ClosedSubschemeProjQuotient.Saturation
public import StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic
public import StacksFrontier.AlgebraicGeometry.EventualClosedRestriction.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.DegreeSectionSurjective
public import StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

set_option maxSynthPendingDepth 3

/-!
# Restriction of forms to `D_z = closure {z}`, in the `Proj`-spelling of the twisting sheaves
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.Chow.N1.Calc.Emb2

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {m : ℕ}

/-- The closed immersion `closure {z} ↪ X ↪ ℙ^m_k`. -/
abbrev jz (ι : X ⟶ PS m k) (z : X) : (Stacks.Chow.integralComponentAt z).subscheme ⟶ PS m k :=
  (Stacks.Chow.integralComponentAt z).subschemeι ≫ ι

theorem pb_id_app {Z Y : Scheme.{u}} (f : Z ⟶ Y) (M : Y.Modules)
    (t : Γ((Scheme.Modules.pullback f).obj M, ⊤)) :
    ConcreteCategory.hom (Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map (𝟙 M)) ⊤) t = t := by
  simp [Scheme.Modules.Hom.id_app]

/-- **(S, surjectivity.)** Restriction of degree-`n` forms to `closure {z}` is onto for `n ≫ 0`
(Serre vanishing for the coherent ideal sheaf; `exists_forall_surjective_pullbackGlobalSection_tensorPower`). -/
theorem proj_restriction_surjective (ι : X ⟶ PS m k) [IsClosedImmersion ι] (z : X) :
    ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective
      (fun a : (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) n =>
        AlgebraicGeometry.pullbackGlobalSections (jz ι z)
          (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ))
          (degreeSection (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) n a)) := by
  set 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k with h𝒮
  haveI : IsClosedImmersion (jz ι z) := inferInstance
  haveI : IsProper (projModelToSpec k m) := inferInstance
  haveI hinv : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj 𝒮) (twistingSheaf 𝒮 1) :=
    inferInstance
  have hA : Stacks.Ample.IsAmple (AlgebraicGeometry.Proj 𝒮) (twistingSheaf 𝒮 1) :=
    Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k m
  have hA' : Scheme.Modules.IsAmple (AlgebraicGeometry.Proj 𝒮) (twistingSheaf 𝒮 1) :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).1 hA
  obtain ⟨n₀, hn₀⟩ := exists_forall_surjective_pullbackGlobalSection_tensorPower
    (projModelToSpec k m) (jz ι z) (twistingSheaf 𝒮 1) hA'
  rw [Filter.eventually_atTop]
  refine ⟨n₀, fun n hn => ?_⟩
  have hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set (MvPolynomial (Fin (m + 1)) k))) = ⊤ := by
    rw [← Stacks.AlgebraicGeometry.ProjTwistMono.range_coe_degree_one 𝒮]
    exact Stacks.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
      (Fin (m + 1)) k
  let e : (tensorPower (AlgebraicGeometry.Proj 𝒮).presheaf
      (AlgebraicGeometry.Proj 𝒮).ringCatSheaf.2 (twistingSheaf 𝒮 1) (n : ℤ) :
        (AlgebraicGeometry.Proj 𝒮).Modules) ≅ twistingSheaf 𝒮 (n : ℤ) :=
    (Stacks.PowerFamilyBridge.tensorPowerModuleIso (AlgebraicGeometry.Proj 𝒮)
      (twistingSheaf 𝒮 1) n) ≪≫
      Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf 𝒮 hgen n
  intro t
  obtain ⟨s, hs⟩ := hn₀ n hn
    (ConcreteCategory.hom (Scheme.Modules.Hom.app ((Scheme.Modules.pullback (jz ι z)).map e.inv) ⊤) t)
  have key : AlgebraicGeometry.pullbackGlobalSections (jz ι z) (twistingSheaf 𝒮 (n : ℤ))
      (ConcreteCategory.hom (Scheme.Modules.Hom.app (X := AlgebraicGeometry.Proj 𝒮) e.hom ⊤) s) = t := by
    refine (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality (jz ι z) e.hom s).trans ?_
    erw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection, hs,
      ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, ← Functor.map_comp,
      Iso.inv_hom_id]
    exact pb_id_app (jz ι z) _ t
  obtain ⟨a, ha⟩ := Stacks.ProjectiveSpace.Cohomology.exists_degreeSection_eq_of_commRing k m n
    (ConcreteCategory.hom (Scheme.Modules.Hom.app (X := AlgebraicGeometry.Proj 𝒮) e.hom ⊤) s)
  exact ⟨a, by beta_reduce; rw [ha]; exact key⟩

/-- **(I, the ideal.)** The homogeneous ideal of equations of `closure {z} ⊂ ℙ^m_k` is the prime
`𝔭 = ι z` (`𝔭` is prime and relevant, `closure {z}` is reduced with generic point `z`). -/
theorem idealOfClosedSubscheme_jz (ι : X ⟶ PS m k) [IsClosedImmersion ι] (z : X) :
    Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.idealOfClosedSubscheme
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (jz ι z) =
    (ι.base z).asHomogeneousIdeal.toIdeal := by
  ext a
  rw [Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.mem_idealOfClosedSubscheme_iff]
  constructor
  · intro h
    rw [← DirectSum.sum_support_decompose
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) a]
    exact Ideal.sum_mem _ fun n _ => (pullback_degreeSection_eq_zero_iff ι z n _).mp (h n)
  · intro ha n
    exact (pullback_degreeSection_eq_zero_iff ι z n _).mpr
      ((ι.base z).asHomogeneousIdeal.isHomogeneous n ha)


end KLOS.Chow.N1.Calc.Emb2

end
