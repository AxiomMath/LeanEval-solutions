module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2Proj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2BridgeTwist
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2BridgeLinear

set_option maxSynthPendingDepth 3

/-!
# The bridge: restriction maps `k[x]_n → Γ(Z, (i^*O1)^{⊗ n})` from the `Proj`-spelling
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.SheafOfModules.Invertible (tensorPower)
open Stacks.EnriquesSeveriZariski

universe u

namespace KLOS.Chow.N1.Calc.Emb2

open KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- Transport of the `k`-structure along an equality of structure morphisms. -/
def castSections (k : Type u) [Field k] {Z : Scheme.{u}} {g g' : Z ⟶ Spec (.of k)} (h : g = g')
    (M : Z.Modules) : globalSectionsOverField k g M ≃ₗ[k] globalSectionsOverField k g' M := by
  subst h; exact LinearEquiv.refl k _

/-- For a homogeneous `a` of degree `n`, its section pulls back to zero iff `a` lies in the
ideal of equations. -/
theorem pullback_degreeSection_eq_zero_iff_mem_ideal {S : Type u} {σ : Type*} [CommRing S] [SetLike σ S]
    [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮] {Z : Scheme.{u}}
    (i : Z ⟶ AlgebraicGeometry.Proj 𝒮) [IsClosedImmersion i] (n : ℕ) (a : 𝒮 n) :
    AlgebraicGeometry.pullbackGlobalSections i (twistingSheaf 𝒮 (n : ℤ)) (degreeSection 𝒮 n a) = 0 ↔
      (a : S) ∈ Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.idealOfClosedSubscheme 𝒮 i := by
  rw [Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.mem_idealOfClosedSubscheme_iff]
  constructor
  · intro h n'
    by_cases hn : n' = n
    · subst hn
      rwa [show DirectSum.decompose 𝒮 (a : S) n' = a from
        Subtype.ext (DirectSum.decompose_of_mem_same 𝒮 a.2)]
    · rw [show DirectSum.decompose 𝒮 (a : S) n' = 0 from
        Subtype.ext (DirectSum.decompose_of_mem_ne 𝒮 a.2 (Ne.symm hn))]
      have h0 : degreeSection 𝒮 n' (0 : 𝒮 n') = 0 := map_zero (degreeSectionHom 𝒮 n')
      rw [h0]; exact map_zero (ConcreteCategory.hom (AlgebraicGeometry.pullbackGlobalSections i (twistingSheaf 𝒮 (n' : ℤ))))
  · intro h
    have := h n
    rwa [show DirectSum.decompose 𝒮 (a : S) n = a from
        Subtype.ext (DirectSum.decompose_of_mem_same 𝒮 a.2)] at this

/-- The map of global sections induced by an isomorphism of modules is bijective. -/
theorem bijective_globalSectionsOverFieldMap_hom {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k))
    {M N : Z.Modules} (e : M ≅ N) :
    Function.Bijective (globalSectionsOverFieldMap k g e.hom) := by
  let G : Z.Modules ⥤ ModuleCat.{u} k :=
    SheafOfModules.evaluation Z.ringCatSheaf (Opposite.op (⊤ : Z.Opens)) ⋙
      ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ ⊤ (by simp)).hom
  have h : globalSectionsOverFieldMap k g e.hom = (G.mapIso e).hom := rfl
  rw [h]
  exact (Iso.toLinearEquiv (G.mapIso e)).bijective

theorem pullbackO1_invertible (ι : X ⟶ PS m k) [IsClosedImmersion ι] (z : X) :
    SheafOfModules.IsInvertible (Stacks.Chow.integralComponentAt z).subscheme.presheaf
      (Stacks.Chow.integralComponentAt z).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt z).subschemeι).obj (O1 ι)) := by
  have h : Stacks.Ample.IsInvertibleModule _
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt z).subschemeι).obj (O1 ι)) := by
    haveI : Stacks.Ample.IsInvertibleModule X (O1 ι) := O1_invertible ι
    infer_instance
  exact h

/-- **(E2b-core.)** Let `ι : X ↪ ℙ^m_k` be a closed immersion over `k`, `z ∈ X`,
`Z = closure {z}` with its reduced structure and `i : Z ↪ X`.  The restriction maps
`k[x]_n → Γ(Z, (i^*ι^*O(1))^{⊗n})` exist as `k`-linear maps `φ n`; for `n ≫ 0` they are surjective,
and `φ n F = 0` iff `F ∈ 𝔭`, where `𝔭` is the homogeneous prime of `ι z`.
Same statement as `exists_restriction_maps` (in `Emb2Hilb.lean`), proved from the `Proj`-spelling
black boxes `proj_restriction_surjective` and `idealOfClosedSubscheme_jz`. -/
theorem exists_restriction_maps' [IsProper f] (ι : X ⟶ PS m k) [IsClosedImmersion ι]
    (hf : f = ι ≫ projModelToSpec k m) (z : X) :
    haveI : IsProper ((Stacks.Chow.integralComponentAt z).subschemeι ≫ f) := inferInstance
    ∃ φ : ∀ n : ℕ, Vt m n k →ₗ[k] ↑(globalSectionsOverField k
        ((Stacks.Chow.integralComponentAt z).subschemeι ≫ f)
        (tensorPower (Stacks.Chow.integralComponentAt z).subscheme.presheaf
          (Stacks.Chow.integralComponentAt z).subscheme.ringCatSheaf.2
          ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt z).subschemeι).obj (O1 ι))
          (n : ℤ))),
      (∀ᶠ n : ℕ in Filter.atTop, Function.Surjective (φ n)) ∧
      ∀ (n : ℕ) (F : Vt m n k), φ n F = 0 ↔ (F : Poly m k) ∈ (ι.base z).asHomogeneousIdeal.toIdeal := by
  subst hf
  haveI := pullbackO1_invertible ι z
  set i := (Stacks.Chow.integralComponentAt z).subschemeι with hi
  have hcomp : jz ι z ≫ projModelToSpec k m = i ≫ ι ≫ projModelToSpec k m := Category.assoc _ _ _
  let e : ∀ n : ℕ, (Scheme.Modules.pullback (jz ι z)).obj
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ)) ≅
      tensorPower (Stacks.Chow.integralComponentAt z).subscheme.presheaf
          (Stacks.Chow.integralComponentAt z).subscheme.ringCatSheaf.2
          ((Scheme.Modules.pullback i).obj (O1 ι)) (n : ℤ) :=
    fun n => (nonempty_pullback_twist_iso_O1 i ι n).some
  let B : ∀ n : ℕ, globalSectionsOverField k (jz ι z ≫ projModelToSpec k m)
      ((Scheme.Modules.pullback (jz ι z)).obj
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ))) →ₗ[k]
      ↑(globalSectionsOverField k (i ≫ ι ≫ projModelToSpec k m)
        (tensorPower (Stacks.Chow.integralComponentAt z).subscheme.presheaf
          (Stacks.Chow.integralComponentAt z).subscheme.ringCatSheaf.2
          ((Scheme.Modules.pullback i).obj (O1 ι)) (n : ℤ))) :=
    fun n => (globalSectionsOverFieldMap k (i ≫ ι ≫ projModelToSpec k m) (e n).hom).hom ∘ₗ
      (castSections k hcomp _).toLinearMap
  have hB : ∀ n, Function.Bijective (B n) := fun n =>
    (bijective_globalSectionsOverFieldMap_hom _ (e n)).comp (castSections k hcomp _).bijective
  let Φ : ∀ n : ℕ, Vt m n k →ₗ[k] globalSectionsOverField k (jz ι z ≫ projModelToSpec k m)
      ((Scheme.Modules.pullback (jz ι z)).obj
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ))) :=
    fun n => (pullbackGlobalSectionsOverField k (projModelToSpec k m) (jz ι z) _) ∘ₗ degLin m n k
  refine ⟨fun n => B n ∘ₗ Φ n, ?_, ?_⟩
  · filter_upwards [proj_restriction_surjective ι z] with n hn
    exact (hB n).2.comp hn
  · intro n F
    have h1 : B n (Φ n F) = 0 ↔ Φ n F = 0 := by
      rw [← map_zero (B n)]; exact (hB n).1.eq_iff
    show (B n ∘ₗ Φ n) F = 0 ↔ _
    rw [LinearMap.comp_apply, h1]
    have h2 : Φ n F = 0 ↔ AlgebraicGeometry.pullbackGlobalSections (jz ι z)
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ))
        (degreeSection (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) n F) = 0 := Iff.rfl
    rw [h2, pullback_degreeSection_eq_zero_iff_mem_ideal _ (jz ι z) n F, idealOfClosedSubscheme_jz ι z]

end KLOS.Chow.N1.Calc.Emb2

end
