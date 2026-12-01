module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

set_option maxSynthPendingDepth 3

/-!
# Residue degrees of finite reduced `k`-schemes

* `KLOS.residueFieldMap_bijective`: a preimmersion induces isomorphisms of residue fields.
* `KLOS.finsum_finrank_residueField_eq_ptsDeg_range`: for a preimmersion `φ : W ⟶ X` over `k`,
  `Σ_{w ∈ W} [κ(w) : k] = ptsDeg f (range φ)`.
* `KLOS.finrank_globalSections_eq_finsum_of_isFinite`: for a reduced scheme `W` finite over `k`,
  `dim_k Γ(W, 𝒪_W) = Σ_{w ∈ W} [κ(w) : k]`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS

variable {k : Type u} [Field k]

/-- A preimmersion induces isomorphisms on residue fields. -/
theorem residueFieldMap_bijective {W X : Scheme.{u}} (φ : W ⟶ X) [IsPreimmersion φ] (w : W) :
    Function.Bijective (φ.residueFieldMap w) := by
  refine ⟨(φ.residueFieldMap w).hom.injective, ?_⟩
  have h : (W.residue w).hom.comp (φ.stalkMap w).hom =
      (φ.residueFieldMap w).hom.comp (X.residue (φ w)).hom := by
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.residue_residueFieldMap]
  have hs : Function.Surjective ((W.residue w).hom.comp (φ.stalkMap w).hom) :=
    (W.residue_surjective w).comp (φ.stalkMap_surjective w)
  rw [h] at hs
  intro y
  obtain ⟨x, hx⟩ := hs y
  exact ⟨X.residue (φ w) x, hx⟩

/-- A preimmersion `φ : W ⟶ X` over `k` gives `k`-isomorphisms `κ_X(φ w) ≃ κ_W(w)`. -/
theorem nonempty_residueField_algEquiv {W X : Scheme.{u}} (φ : W ⟶ X) [IsPreimmersion φ]
    (f : X ⟶ Spec (.of k)) (w : W) :
    letI := residueAlgebra f (φ w)
    letI := residueAlgebra (φ ≫ f) w
    Nonempty (X.residueField (φ w) ≃ₐ[k] W.residueField w) := by
  letI := residueAlgebra f (φ w)
  letI := residueAlgebra (φ ≫ f) w
  refine ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (φ.residueFieldMap w).hom
    (residueFieldMap_bijective φ w)) fun c => ?_⟩
  change (φ.residueFieldMap w).hom (X.evaluation ⊤ (φ w) trivial
      (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) =
    W.evaluation ⊤ w trivial ((φ ≫ f).appTop ((Scheme.ΓSpecIso (.of k)).inv c))
  rw [Scheme.Hom.comp_appTop]
  exact Scheme.Γevaluation_naturality_apply φ w _

/-- For a preimmersion `φ : W ⟶ X` over `k`, `Σ_{w ∈ W} [κ(w) : k] = ptsDeg f (range φ)`. -/
theorem finsum_finrank_residueField_eq_ptsDeg_range {W X : Scheme.{u}} (φ : W ⟶ X)
    [IsPreimmersion φ] (f : X ⟶ Spec (.of k)) :
    (∑ᶠ w : W, letI := residueAlgebra (φ ≫ f) w; Module.finrank k (W.residueField w)) =
      ptsDeg f (Set.range φ) := by
  unfold ptsDeg
  rw [← finsum_comp_equiv (Equiv.ofInjective _ φ.isEmbedding.injective)]
  refine finsum_congr fun w => ?_
  obtain ⟨e⟩ := nonempty_residueField_algEquiv φ f w
  letI := residueAlgebra f (φ w)
  letI := residueAlgebra (φ ≫ f) w
  exact e.toLinearEquiv.finrank_eq.symm

theorem ptsDeg_univ {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    ptsDeg f Set.univ =
      ∑ᶠ x : X, letI := residueAlgebra f x; Module.finrank k (X.residueField x) := by
  unfold ptsDeg
  exact finsum_comp_equiv (Equiv.Set.univ X)
    (f := fun x => letI := residueAlgebra f x; Module.finrank k (X.residueField x))

/-- `dim_k A = Σ_{𝔭 ∈ Spec A} [κ(𝔭) : k]` for a finite reduced `k`-algebra `A`. -/
theorem finrank_eq_finsum_residueField_spec (A : CommRingCat.{u}) (φk : k →+* A)
    [_root_.IsReduced A] (hfin : letI := φk.toAlgebra; Module.Finite k A) :
    letI := φk.toAlgebra
    Module.finrank k A = ∑ᶠ p : Spec A,
      letI := residueAlgebra (Spec.map (CommRingCat.ofHom φk)) p
      Module.finrank k ((Spec A).residueField p) := by
  letI := φk.toAlgebra
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  have key : ∀ p : Spec A,
      (letI := residueAlgebra (Spec.map (CommRingCat.ofHom φk)) p;
        Module.finrank k ((Spec A).residueField p)) =
      Module.finrank k (A ⧸ (IsArtinianRing.primeSpectrumEquivMaximalSpectrum p).asIdeal) := by
    intro p
    letI := residueAlgebra (Spec.map (CommRingCat.ofHom φk)) p
    haveI : p.asIdeal.IsMaximal := (IsArtinianRing.primeSpectrumEquivMaximalSpectrum p).isMaximal
    let e : (A ⧸ p.asIdeal) ≃+* (Spec A).residueField p :=
      (RingEquiv.ofBijective _ p.asIdeal.bijective_algebraMap_quotient_residueField).trans
        (Scheme.Spec.residueFieldIso A p).symm.commRingCatIsoToRingEquiv
    have he : ∀ c : k, e (algebraMap k (A ⧸ p.asIdeal) c) = algebraMap k _ c := by
      intro c
      have h1 := congrArg (fun g => g.hom (φk c)) (Scheme.Spec.algebraMap_residueFieldIso_inv A p)
      have h2 := congrArg (fun g => g.hom c)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φk))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1 h2
      change (Scheme.Spec.residueFieldIso A p).inv (algebraMap (A ⧸ p.asIdeal)
        p.asIdeal.ResidueField (Ideal.Quotient.mk _ (φk c))) = (Spec A).residue p
          ((Spec A).presheaf.germ ⊤ p trivial ((Spec.map (CommRingCat.ofHom φk)).appTop
            ((Scheme.ΓSpecIso (.of k)).inv c)))
      rw [← h2, Ideal.algebraMap_quotient_residueField_mk]
      exact h1
    exact (AlgEquiv.ofRingEquiv (f := e) he).toLinearEquiv.finrank_eq.symm
  rw [finsum_congr key]
  rw [show (∑ᶠ p : Spec A, Module.finrank k
      (A ⧸ (IsArtinianRing.primeSpectrumEquivMaximalSpectrum p).asIdeal)) =
      ∑ᶠ m : MaximalSpectrum A, Module.finrank k (A ⧸ m.asIdeal) from
    finsum_comp_equiv IsArtinianRing.primeSpectrumEquivMaximalSpectrum
      (f := fun m : MaximalSpectrum A => Module.finrank k (A ⧸ m.asIdeal))]
  haveI := Fintype.ofFinite (MaximalSpectrum A)
  rw [finsum_eq_sum_of_fintype]
  rw [((IsArtinianRing.equivPi A).restrictScalars k).toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]

/-- For a reduced scheme `W` finite over `k`, `dim_k Γ(W, 𝒪_W) = Σ_{w ∈ W} [κ(w) : k]`. -/
theorem finrank_globalSections_eq_finsum_of_isFinite {W : Scheme.{u}} (h : W ⟶ Spec (.of k))
    [IsFinite h] [IsReduced W] :
    letI : Algebra k Γ(W, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop).hom.toAlgebra
    Module.finrank k Γ(W, ⊤) =
      ∑ᶠ w : W, letI := residueAlgebra h w; Module.finrank k (W.residueField w) := by
  haveI : IsAffine W := isAffine_of_isAffineHom h
  have hfin : letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop).hom.toAlgebra
      Module.Finite k Γ(W, ⊤) :=
    RingHom.Finite.comp h.finite_appTop
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  have hφ : W.isoSpec.inv ≫ h =
      Spec.map (CommRingCat.ofHom ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop).hom) := by
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  rw [finrank_eq_finsum_residueField_spec Γ(W, ⊤) _ hfin, ← hφ,
    finsum_finrank_residueField_eq_ptsDeg_range, (W.isoSpec.inv).surjective.range_eq,
    ptsDeg_univ]

end KLOS

end
