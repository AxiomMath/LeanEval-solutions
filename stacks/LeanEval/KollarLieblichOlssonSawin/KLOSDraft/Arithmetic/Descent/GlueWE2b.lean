module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWEMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWE2Alg

set_option maxSynthPendingDepth 3

/-!
# Faithfully flat descent of points, and `relWeil` for the test ring

Final step of the Weil-extension (WE) part of the relative-Jacobian gluing. Sections of an
abelian scheme (or any separated, locally finitely presented scheme) `J` over `Spec A` that are
given generically and extend after a faithfully flat base change of domains `S → S'` extend over
`S` itself, by descending the partial map `Spec S ⇢ J` and gluing local extensions. This is applied
to the test ring `testRing K Rr` and its base change to `AlgebraicClosure K`, where the extension
property is `exists_hom_closed`.

## Main results
* `KLOS.Descent.WE.flat_surj_specMap` : `Spec S' → Spec S` is flat and surjective for a faithfully
  flat `S → S'`.
* `KLOS.Descent.WE.exists_extend_descent` : a generic point `Spec (Frac S) → J` over `Spec A`
  extends to `Spec S → J` as soon as the base-changed partial maps over `Spec S'` extend.
* `KLOS.Descent.relWeil_testRing` : `relWeil` for the test ring over `k[X]_f` (the final name,
  replacing the general `relWeil` of `GlueB2fg`); used in `GlueWEMain`, `GlueWE`, `GlueWEAlg`,
  `GGlueWEAlg` and `RelJacobianStage`.

## References
* [Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*], Lang–Néron descent (see `BLUEPRINT-LangNeron.md`).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Polynomial KLOS.Neron.Spec

universe u

namespace KLOS.Descent.WE

theorem flat_surj_specMap (S S' : Type u) [CommRing S] [CommRing S'] [Algebra S S']
    [Module.FaithfullyFlat S S'] :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap S S'))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := by
  constructor
  · rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff).mpr inferInstance
  · exact ⟨fun y => by
      obtain ⟨x, hx⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := S) (B := S') y
      exact ⟨x, hx⟩⟩

theorem exists_extend_descent {A : CommRingCat.{u}} (J : Over (Spec A))
    [LocallyOfFinitePresentation J.hom] [IsSeparated J.hom] [LocallyOfFiniteType J.hom]
    (S S' : Type u) [CommRing S] [CommRing S'] [IsDomain S] [IsDomain S'] [Algebra S S']
    [Module.FaithfullyFlat S S'] (ψ : A ⟶ CommRingCat.of S)
    (H : ∀ f' : (Spec (CommRingCat.of S')).PartialMap J.left,
      f'.hom ≫ J.hom = f'.domain.ι ≫ Spec.map (ψ ≫ CommRingCat.ofHom (algebraMap S S')) →
      ∃ φ : Spec (CommRingCat.of S') ⟶ J.left,
        φ ≫ J.hom = Spec.map (ψ ≫ CommRingCat.ofHom (algebraMap S S')) ∧ f'.domain.ι ≫ φ = f'.hom)
    (t : Spec (CommRingCat.of (FractionRing S)) ⟶ J.left)
    (ht : t ≫ J.hom = Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) ≫
      Spec.map ψ) :
    ∃ s : Spec (CommRingCat.of S) ⟶ J.left, s ≫ J.hom = Spec.map ψ ∧
      Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) ≫ s = t := by
  obtain ⟨e, he, hfac⟩ := KLOS.Neron.Spec.GenericFibre.exists_iso_spec_stalk
    (U := Spec (CommRingCat.of S)) (CommRingCat.of S) (𝟙 _)
  haveI := he
  have hfac' : e ≫ (Spec (CommRingCat.of S)).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of S))) =
      Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) := by
    simpa using hfac
  have hσ : (inv e ≫ t) ≫ J.hom = (Spec (CommRingCat.of S)).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of S))) ≫ Spec.map ψ := by
    rw [Category.assoc, ht, ← hfac', Category.assoc, IsIso.inv_hom_id_assoc]
  let f := Scheme.PartialMap.ofFromSpecStalk (Spec.map ψ) J.hom
    (x := genericPoint (Spec (CommRingCat.of S))) (inv e ≫ t) hσ
  have hη := Scheme.PartialMap.mem_domain_ofFromSpecStalk (Spec.map ψ) J.hom
    (x := genericPoint (Spec (CommRingCat.of S))) (inv e ≫ t) hσ
  have hfo : f.hom ≫ J.hom = f.domain.ι ≫ Spec.map ψ := by
    simpa using Scheme.PartialMap.ofFromSpecStalk_comp (Spec.map ψ) J.hom
      (x := genericPoint (Spec (CommRingCat.of S))) (inv e ≫ t) hσ
  have hfs : f.domain.fromSpecStalkOfMem _ hη ≫ f.hom = inv e ≫ t :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk (Spec.map ψ) J.hom
      (x := genericPoint (Spec (CommRingCat.of S))) (inv e ≫ t) hσ
  obtain ⟨hflat, hsurj⟩ := flat_surj_specMap S S'
  set p := Spec.map (CommRingCat.ofHom (algebraMap S S')) with hp
  haveI := hflat
  haveI := hsurj
  have hDne : ((f.domain : (Spec (CommRingCat.of S)).Opens) : Set (Spec (CommRingCat.of S))).Nonempty :=
    ⟨_, hη⟩
  have hD'ne : ((p ⁻¹ᵁ f.domain : (Spec (CommRingCat.of S')).Opens) :
      Set (Spec (CommRingCat.of S'))).Nonempty := by
    obtain ⟨t', ht'⟩ := hDne
    obtain ⟨w, rfl⟩ := Scheme.Hom.surjective p t'
    exact ⟨w, ht'⟩
  let res := p.resLE f.domain (p ⁻¹ᵁ f.domain) le_rfl
  let f' : (Spec (CommRingCat.of S')).PartialMap J.left :=
    ⟨p ⁻¹ᵁ f.domain, (p ⁻¹ᵁ f.domain).2.dense hD'ne, res ≫ f.hom⟩
  have hf' : f'.hom ≫ J.hom = f'.domain.ι ≫
      Spec.map (ψ ≫ CommRingCat.ofHom (algebraMap S S')) := by
    show (res ≫ f.hom) ≫ J.hom = (p ⁻¹ᵁ f.domain).ι ≫ _
    rw [Category.assoc, hfo, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Spec.map_comp]
  obtain ⟨g, hg1, hg2⟩ := H f' hf'
  have hloc := fun z => KLOS.AV.descent_local_extension (R := A) (Spec.map ψ) J.hom p f.domain
    hDne f.hom hfo g hg2 z
  letI : (Spec (CommRingCat.of S)).Over (Spec A) := ⟨Spec.map ψ⟩
  letI : J.left.Over (Spec A) := ⟨J.hom⟩
  haveI : J.left.IsSeparated := by
    have : (terminal.from J.left : J.left ⟶ _) = J.hom ≫ terminal.from _ := terminal.hom_ext _ _
    rw [Scheme.isSeparated_iff, this]
    infer_instance
  haveI : f.IsOver (Spec A) := ⟨hfo⟩
  obtain ⟨φ, hφ1, hφ2⟩ := KLOS.AV.exists_hom_of_local_extensions (S := Spec A) f hloc
  refine ⟨φ, hφ1, ?_⟩
  rw [← hfac', Category.assoc, ← Scheme.Opens.fromSpecStalkOfMem_ι f.domain _ hη,
    Category.assoc, hφ2, hfs]
  simp

end KLOS.Descent.WE

namespace KLOS.Descent

variable {k : Type u} [Field k] {f : k[X]}

/-- **`relWeil` for the test ring** (final name; replaces the general `relWeil` in `GlueB2fg`). -/
theorem relWeil_testRing {J : Over (Spec (CommRingCat.of (Localization.Away f)))}
    [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] (K : Type u) [Field K] [Algebra k K]
    (Rr : Type u) [CommRing Rr] [Algebra K Rr] [IsDomain Rr] [Algebra.Smooth K Rr]
    [Algebra.IsGeometricallyIntegral K Rr] (hf : f ≠ 0) [IsDomain (testRing (f := f) K Rr)]
    (t : PtsAt J ((algebraMap (testRing (f := f) K Rr)
      (FractionRing (testRing (f := f) K Rr))).comp (psiS (f := f) K Rr))) :
    ∃ s : PtsAt J (psiS (f := f) K Rr),
      PtsAt.map J (algebraMap _ (FractionRing (testRing (f := f) K Rr))) rfl s = t := by
  classical
  let K' := AlgebraicClosure K
  let Rr' := WE.RrBC (K := K) K' Rr
  haveI : IsDomain Rr' := Algebra.IsGeometricallyIntegral.isDomain_tensorProduct K K' Rr
  haveI : Algebra.IsGeometricallyIntegral K' Rr' := WE.isGeometricallyIntegral_baseChange K K' Rr
  haveI : IsDomain (K' ⊗[k] Localization.Away f) := WE.isDomain_tensor_away K' hf
  haveI : IsDomain (testRing (f := f) K' Rr') :=
    WE.isDomain_tensor_domains K' (K' ⊗[k] Localization.Away f) Rr'
  letI : Algebra (testRing (f := f) K Rr) (testRing (f := f) K' Rr') :=
    (WE.pS (f := f) K K' Rr).toAlgebra
  haveI := WE.faithfullyFlat_pS (f := f) K K' Rr
  let S := testRing (f := f) K Rr
  let ψ : CommRingCat.of (Localization.Away f) ⟶ CommRingCat.of S :=
    CommRingCat.ofHom (psiS (f := f) K Rr)
  have hpsi : ψ ≫ CommRingCat.ofHom (algebraMap S (testRing (f := f) K' Rr')) =
      CommRingCat.ofHom (psiS (f := f) K' Rr') := by
    ext a
    exact RingHom.congr_fun (WE.pS_psiS (f := f) K K' Rr) a
  haveI : LocallyOfFiniteType J.hom := inferInstance
  have H : ∀ f' : (Spec (CommRingCat.of (testRing (f := f) K' Rr'))).PartialMap J.left,
      f'.hom ≫ J.hom = f'.domain.ι ≫
        Spec.map (ψ ≫ CommRingCat.ofHom (algebraMap S (testRing (f := f) K' Rr'))) →
      ∃ φ : Spec (CommRingCat.of (testRing (f := f) K' Rr')) ⟶ J.left,
        φ ≫ J.hom = Spec.map (ψ ≫ CommRingCat.ofHom (algebraMap S (testRing (f := f) K' Rr'))) ∧
          f'.domain.ι ≫ φ = f'.hom := by
    intro f' hf'
    rw [hpsi] at hf' ⊢
    exact exists_hom_closed K' Rr' hf f' hf'
  have ht : t.left ≫ J.hom = Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) ≫
      Spec.map ψ := by
    have := Over.w t
    simpa [ψ, ← Spec.map_comp] using this
  obtain ⟨s0, hs0, hs0'⟩ := WE.exists_extend_descent J S (testRing (f := f) K' Rr') ψ H t.left ht
  refine ⟨Over.homMk s0 hs0, ?_⟩
  apply Over.OverMorphism.ext
  exact hs0'

end KLOS.Descent

end
