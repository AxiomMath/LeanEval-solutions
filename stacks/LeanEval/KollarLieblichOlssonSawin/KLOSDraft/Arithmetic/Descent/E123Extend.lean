module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Ring
public import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.Extension

set_option maxSynthPendingDepth 3

/-!
# Extending a morphism from a principal open of `Spec A` to a proper `Spec A`-scheme

For a Dedekind-type domain `A` (Noetherian, integrally closed, dimension `≤ 1`) and a proper
`Spec A`-scheme `Y`: every morphism `Spec A_a ⟶ Y` over `Spec A` extends to a section
`Spec A ⟶ Y` (Stacks 0BX7 at each closed point, then the rational-map glueing of Mathlib).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.E123

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Ring.KrullDimLE 1 A]

theorem isDedekindDomain_of_krullDimLE_one : IsDedekindDomain A := by
  haveI : Ring.DimensionLEOne A :=
    ⟨fun hp hpp => Ring.krullDimLE_one_iff_of_isPrime_bot.mp ‹_› _ hp hpp⟩
  exact {}

/-- Stalks of `Spec A` at nonzero primes are discrete valuation rings. -/
theorem stalk_dvr (x : PrimeSpectrum A) (hx : x.asIdeal ≠ ⊥) :
    ∃ (_ : IsDomain ((Spec (CommRingCat.of A)).presheaf.stalk x)),
      IsDiscreteValuationRing ((Spec (CommRingCat.of A)).presheaf.stalk x) := by
  haveI := isDedekindDomain_of_krullDimLE_one (A := A)
  haveI : x.asIdeal.IsPrime := x.isPrime
  haveI : IsDiscreteValuationRing (Localization.AtPrime x.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hx _
  have key : Localization.AtPrime x.asIdeal ≃ₐ[A] (Spec.structureSheaf A).presheaf.stalk x :=
    IsLocalization.algEquiv x.asIdeal.primeCompl _ _
  let e : Localization.AtPrime x.asIdeal ≃+* (Spec (CommRingCat.of A)).presheaf.stalk x :=
    { toFun := key, invFun := key.symm, left_inv := key.left_inv, right_inv := key.right_inv,
      map_mul' := key.map_mul, map_add' := key.map_add }
  haveI : IsDomain ((Spec (CommRingCat.of A)).presheaf.stalk x) := e.symm.toMulEquiv.isDomain
  exact ⟨inferInstance, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e⟩


/-- **Extension of a morphism across the closed points.** -/
theorem section_extension (Y : Scheme.{u}) (pY : Y ⟶ Spec (CommRingCat.of A)) [IsProper pY]
    (a : A) (ha : a ≠ 0) (f : Spec (CommRingCat.of (Localization.Away a)) ⟶ Y)
    (hf : f ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))) :
    ∃ g : Spec (CommRingCat.of A) ⟶ Y, g ≫ pY = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ g = f := by
  classical
  let X : Scheme.{u} := Spec (CommRingCat.of A)
  let ja : Spec (CommRingCat.of (Localization.Away a)) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
  haveI : IsOpenImmersion ja := inferInstance
  haveI : IsSeparated pY := inferInstance
  haveI : Y.IsSeparated := by
    have : IsSeparated (pY ≫ terminal.from X) := inferInstance
    exact ⟨by rw [← terminal.comp_from pY]; infer_instance⟩
  let U0 := ja.opensRange
  have hS : Submonoid.powers a ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors ha
  haveI : Nontrivial (Localization.Away a) :=
    (IsLocalization.injective (Localization.Away a) hS).nontrivial
  haveI : Nonempty (Spec (CommRingCat.of (Localization.Away a))) :=
    (PrimeSpectrum.nonempty_iff_nontrivial).2 inferInstance
  have hdense : Dense (U0 : Set X) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of (Localization.Away a))))
    exact U0.isOpen.dense ⟨ja z, ⟨z, rfl⟩⟩
  let p0 : X.PartialMap Y := ⟨U0, hdense, ja.isoOpensRange.inv ≫ f⟩
  have hp0 : p0.hom ≫ pY = U0.ι ≫ 𝟙 X := by
    show (ja.isoOpensRange.inv ≫ f) ≫ pY = U0.ι ≫ 𝟙 X
    rw [Category.assoc, hf, Category.comp_id]
    exact Scheme.Hom.isoOpensRange_inv_comp ja
  let r := p0.toRationalMap
  have hdom : ∀ x : X, x ∈ r.domain := by
    intro x
    by_cases hxU : x ∈ U0
    · exact Scheme.RationalMap.mem_domain.2 ⟨p0, hxU, rfl⟩
    have hx0 : x.asIdeal ≠ ⊥ := by
      intro hx
      apply hxU
      obtain ⟨z, hz⟩ := (⟨ja (Classical.choice inferInstance), ⟨_, rfl⟩⟩ : (U0 : Set X).Nonempty)
      let x' : PrimeSpectrum A := x
      let z' : PrimeSpectrum A := z
      have hle : x' ≤ z' := by
        rw [← PrimeSpectrum.asIdeal_le_asIdeal]
        show x.asIdeal ≤ z.asIdeal
        rw [hx]
        exact bot_le
      have hspec := (PrimeSpectrum.le_iff_specializes x' z').1 hle
      exact hspec.mem_open U0.isOpen hz
    obtain ⟨hdomain, hdvr⟩ := stalk_dvr (A := A) x hx0
    haveI := hdomain
    haveI := hdvr
    haveI : IsNoetherian X := inferInstance
    obtain ⟨U', hUU', hxU', f', hf'Y, hf'r⟩ := exists_open_extension_of_valuationRing_stalk
      (𝟙 X) pY x U0 p0.hom hp0 (by rw [hdense.closure_eq]; trivial) (Or.inr inferInstance)
    let p' : X.PartialMap Y := ⟨U', hdense.mono hUU', f'⟩
    have hp' : p'.toRationalMap = r := by
      refine Scheme.PartialMap.toRationalMap_eq_iff.mpr ⟨U0, hdense, hUU', le_rfl, ?_⟩
      show X.homOfLE hUU' ≫ f' = X.homOfLE le_rfl ≫ p0.hom
      rw [hf'r]; simp
    exact Scheme.RationalMap.mem_domain.2 ⟨p', hxU', hp'⟩
  let p : X.PartialMap Y := r.toPartialMap
  have hpdom : p.domain = ⊤ := top_unique fun x _ => hdom x
  let e : p.domain.toScheme ≅ X := X.isoOfEq hpdom ≪≫ Scheme.topIso X
  let g : X ⟶ Y := e.inv ≫ p.hom
  have heInvι : e.inv ≫ p.domain.ι = 𝟙 X := by
    calc
      e.inv ≫ p.domain.ι = X.topIso.inv ≫
          ((X.isoOfEq hpdom).inv ≫ p.domain.ι) := by simp [e]
      _ = X.topIso.inv ≫ (⊤ : X.Opens).ι := by rw [Scheme.isoOfEq_inv_ι]
      _ = 𝟙 X := by simp
  have hpr : p.toRationalMap = p0.toRationalMap := Scheme.RationalMap.toRationalMap_toPartialMap r
  obtain ⟨W, hW, hWp, hW0, heq⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hpr
  change X.homOfLE hWp ≫ p.hom = X.homOfLE hW0 ≫ p0.hom at heq
  haveI : IsDominant W.ι := Opens.isDominant_ι hW
  have hWg : W.ι ≫ g = X.homOfLE hW0 ≫ p0.hom := by
    have h1 : W.ι ≫ e.inv = X.homOfLE hWp := by
      rw [← cancel_mono p.domain.ι, Category.assoc, heInvι, Category.comp_id, Scheme.homOfLE_ι]
    show W.ι ≫ e.inv ≫ p.hom = _
    rw [← Category.assoc, h1, heq]
  have hgY : g ≫ pY = 𝟙 X := by
    refine ext_of_isDominant_of_isSeparated (terminal.from X) (terminal.hom_ext _ _) W.ι ?_
    rw [← Category.assoc W.ι g, hWg, Category.assoc, hp0, Category.comp_id, Scheme.homOfLE_ι,
      Category.comp_id]
  have hU0g : U0.ι ≫ g = p0.hom := by
    haveI : IsDominant (X.homOfLE hW0 ≫ U0.ι) := by
      rw [Scheme.homOfLE_ι]; infer_instance
    haveI : IsDominant (X.homOfLE hW0) :=
      IsDominant.of_comp_of_isOpenImmersion (X.homOfLE hW0) U0.ι
    refine ext_of_isDominant_of_isSeparated (terminal.from Y) (terminal.hom_ext _ _)
      (X.homOfLE hW0) ?_
    rw [← Category.assoc, Scheme.homOfLE_ι, hWg]
  refine ⟨g, hgY, ?_⟩
  have hja : ja = ja.isoOpensRange.hom ≫ U0.ι := (Scheme.Hom.isoOpensRange_hom_ι ja).symm
  show ja ≫ g = f
  rw [hja, Category.assoc, hU0g]
  show ja.isoOpensRange.hom ≫ ja.isoOpensRange.inv ≫ f = f
  simp

end KLOS.Descent.E123

end
