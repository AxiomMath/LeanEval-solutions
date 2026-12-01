module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceTorsion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval

set_option maxSynthPendingDepth 3

/-!
# G5: finitely many `n`-torsion sections of an abelian scheme over a domain

`𝒥[n] = Spec 𝒜` with `𝒜` a finite `A`-algebra (`[n]` finite); an `n`-torsion section is an `A`-algebra
map `𝒜 → A`, and there are finitely many (`𝒜 →ₐ[A] Frac A` is finite).  Also: `ofSection` at
`Ω = k` is injective.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent.Glue

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- `n`-torsion sections of an abelian scheme over a domain finite type over `k` (char `0`). -/
theorem torsion_sections_finite_proof [CharZero k] [IsDomain A] [Algebra.FiniteType k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (n : ℕ) (hn : 0 < n) : {g : Sections J | g ^ n = 1}.Finite := by
  let m : J ⟶ J := (𝟙 J) ^ n
  haveI : IsFinite m.left := isFinite_zpow_left (k := k) n hn J
  let e : Spec (CommRingCat.of A) ⟶ J.left := (η[J]).left
  haveI : IsFinite (pullback.fst e m.left) := inferInstance
  haveI : IsAffineHom (pullback.fst e m.left) := inferInstance
  haveI : IsAffine (pullback e m.left) := isAffine_of_isAffineHom (pullback.fst e m.left)
  let T := pullback e m.left
  let e' : T ≅ Spec Γ(T, ⊤) := T.isoSpec
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of A ⟶ Γ(T, ⊤),
      Spec.map φ = e'.inv ≫ pullback.fst e m.left := Spec.map_surjective _
  haveI : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  letI : Algebra A Γ(T, ⊤) := φ.hom.toAlgebra
  haveI : Module.Finite A Γ(T, ⊤) := finite_of_isFinite_spec φ
  -- the map from torsion sections to algebra homomorphisms
  have key : ∀ g : Sections J, g ^ n = 1 → ∃ χ : Γ(T, ⊤) →ₐ[A] A,
      g.left = Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ e'.inv ≫ pullback.snd e m.left := by
    intro g hg
    have h1 : g ≫ m = 1 := by
      have : g ≫ (𝟙 J) ^ n = (g ≫ 𝟙 J) ^ n := MonObj.comp_pow _ _ _
      rw [Category.comp_id] at this
      exact this.trans hg
    have hs' : 𝟙 _ ≫ e = g.left ≫ m.left := by
      have h2 := congrArg Over.Hom.left h1
      rw [Hom.one_def] at h2
      simp only [Over.comp_left] at h2
      rw [toUnit_left] at h2
      simpa using h2.symm
    let ℓ : Spec (CommRingCat.of A) ⟶ T := pullback.lift (𝟙 _) g.left hs'
    obtain ⟨χ0, hχ0⟩ : ∃ χ : Γ(T, ⊤) ⟶ CommRingCat.of A, Spec.map χ = ℓ ≫ e'.hom :=
      Spec.map_surjective _
    have hχφ : φ ≫ χ0 = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hχ0, hφ]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [show ℓ ≫ pullback.fst e m.left = 𝟙 _ from pullback.lift_fst _ _ _]
      simp
    have hcomm : ∀ a : A, χ0 (φ a) = a := fun a =>
      congrArg (fun t => t a) (congrArg CommRingCat.Hom.hom hχφ)
    refine ⟨{ χ0.hom with commutes' := hcomm }, ?_⟩
    have hℓ : ℓ = Spec.map χ0 ≫ e'.inv := by rw [hχ0]; simp
    have : g.left = ℓ ≫ pullback.snd e m.left := (pullback.lift_snd _ _ _).symm
    rw [this, hℓ]
    simp
  choose χ hχ using key
  haveI : Finite (Γ(T, ⊤) →ₐ[A] FractionRing A) := inferInstance
  haveI : Finite (Γ(T, ⊤) →ₐ[A] A) := Finite.of_injective
    (fun c : Γ(T, ⊤) →ₐ[A] A => (IsScalarTower.toAlgHom A A (FractionRing A)).comp c)
    (fun c c' h => by
      ext x
      exact IsFractionRing.injective A (FractionRing A) (congrArg (fun f => f x) h))
  have hfin : Finite {g : Sections J // g ^ n = 1} := Finite.of_injective
    (fun g : {g : Sections J // g ^ n = 1} => χ g.1 g.2) (by
      intro g g' h
      apply Subtype.ext
      apply Over.OverMorphism.ext
      have e1 := hχ g.1 g.2
      have e2 := hχ g'.1 g'.2
      show g.1.left = g'.1.left
      rw [e1, e2]
      simp only at h
      rw [h])
  exact Set.finite_coe_iff.mp hfin

theorem ptsToSections_ofSection (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (g : Sections J) : ptsToSections (PtsAt.ofSection J (algebraMap A A) g) = g := by
  apply Over.OverMorphism.ext
  simp [ptsToSections, PtsAt.ofSection, spec_algebraMap_self, toUnit_left]

/-- `𝒥(A) → 𝒥(k ⊗ A)` is injective. -/
theorem ofSection_injective_self (J : Over (Spec (CommRingCat.of A))) [GrpObj J] :
    Function.Injective (PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k)) := by
  have h : ((Algebra.TensorProduct.rid k k A).toAlgHom.toRingHom).comp
      (baseChangeHom (k := k) (A := A) k) = algebraMap A A := by
    ext x; simp [baseChangeHom, Algebra.TensorProduct.algebraMap_apply]
  intro g g' hgg
  have := congrArg (fun p => ptsToSections (PtsAt.map J (Algebra.TensorProduct.rid k k A).toAlgHom.toRingHom h p)) hgg
  simp only [PtsAt.map_ofSection] at this
  rw [ptsToSections_ofSection, ptsToSections_ofSection] at this
  exact this

theorem torsion_sections_finite_ofSection [CharZero k] [IsDomain A] [Algebra.FiniteType k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (n : ℕ) (hn : 0 < n) :
    {g : Sections J | PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) g ^ n = 1}.Finite := by
  refine (torsion_sections_finite_proof (k := k) J n hn).subset fun g hg => ?_
  apply ofSection_injective_self (k := k) J
  rw [map_pow, hg, map_one]

end KLOS.Descent.Glue

end
