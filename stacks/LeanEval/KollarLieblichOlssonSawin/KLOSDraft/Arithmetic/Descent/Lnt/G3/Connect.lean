module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.AlgTriv

set_option maxSynthPendingDepth 3

/-!
# Connecting two `K`-points of an integral variety

If `W` is an integral `K`-scheme of finite type and `w w'` are `K`-points of `W`, then for every
invertible sheaf `𝓛` on `S ×_K W` the class `[𝓛_{w'}] - [𝓛_w]` is algebraically trivial.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt.G3

variable {K : Type u} [Field K] {S : Scheme.{u}} (f : S ⟶ Spec (.of K))

/-- The map `S ×_K W' ⟶ S ×_K W` induced by `φ : W' ⟶ W` over `K`. -/
def famMap {W W' : Scheme.{u}} (h : W ⟶ Spec (.of K)) (h' : W' ⟶ Spec (.of K)) (φ : W' ⟶ W)
    (hφ : φ ≫ h = h') : pullback f h' ⟶ pullback f h :=
  pullback.map f h' f h (𝟙 S) φ (𝟙 _) (by simp) (by simp [hφ])

theorem fibreInc_fst {V : Scheme.{u}} (g : V ⟶ Spec (.of K)) (v : Spec (.of K) ⟶ V)
    (hv : v ≫ g = 𝟙 _) : fibreInc f g v hv ≫ pullback.fst f g = 𝟙 S := pullback.lift_fst _ _ _

theorem fibreInc_snd {V : Scheme.{u}} (g : V ⟶ Spec (.of K)) (v : Spec (.of K) ⟶ V)
    (hv : v ≫ g = 𝟙 _) : fibreInc f g v hv ≫ pullback.snd f g = f ≫ v := pullback.lift_snd _ _ _

theorem fibreInc_famMap {W W' : Scheme.{u}} (h : W ⟶ Spec (.of K)) (h' : W' ⟶ Spec (.of K))
    (φ : W' ⟶ W) (hφ : φ ≫ h = h') (w : Spec (.of K) ⟶ W') (hw : w ≫ h' = 𝟙 _) :
    fibreInc f h' w hw ≫ famMap f h h' φ hφ = fibreInc f h (w ≫ φ) (by rw [Category.assoc, hφ, hw]) := by
  apply pullback.hom_ext
  · simp [famMap, fibreInc_fst]
  · simp [famMap]
    rw [← Category.assoc, fibreInc_snd, Category.assoc, fibreInc_snd]

theorem fibreClass_famMap {W W' : Scheme.{u}} (h : W ⟶ Spec (.of K)) (h' : W' ⟶ Spec (.of K))
    (φ : W' ⟶ W) (hφ : φ ≫ h = h') (L : Pic (pullback f h)) (w : Spec (.of K) ⟶ W')
    (hw : w ≫ h' = 𝟙 _) :
    fibreClass f h' (Stacks.SheafOfModules.pullbackPicardHom (famMap f h h' φ hφ) L) w hw =
      fibreClass f h L (w ≫ φ) (by rw [Category.assoc, hφ, hw]) := by
  rw [fibreClass, fibreClass, ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply,
    fibreInc_famMap]

/-- Differences of fibres along `K`-points of an affine integral variety `Spec R` mapping to `W`
are algebraically trivial. -/
theorem fibre_sub_mem_of_spec {W : Scheme.{u}} (h : W ⟶ Spec (.of K)) (R : Type u) [CommRing R]
    [Algebra K R] [IsDomain R] [Algebra.FiniteType K R] (ψ : Spec (.of R) ⟶ W)
    (hψ : ψ ≫ h = specOver K R) (L : Pic (pullback f h)) (a b : R →ₐ[K] K) :
    fibreClass f h L (specPt b ≫ ψ) (by rw [Category.assoc, hψ, specPt_comp]) -
      fibreClass f h L (specPt a ≫ ψ) (by rw [Category.assoc, hψ, specPt_comp]) ∈
      algTrivSubgroup f := by
  have e := fibreClass_famMap f h (specOver K R) ψ hψ L
  apply AddSubgroup.subset_closure
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
    Stacks.SheafOfModules.pullbackPicardHom (famMap f h (specOver K R) ψ hψ) L, a, b,
    by rw [e, e]⟩

/-- Smooth version: differences of fibres along `K`-points of an affine integral variety `Spec R` mapping to `W`
are algebraically trivial. -/
theorem fibre_sub_mem_of_spec_sm {W : Scheme.{u}} (h : W ⟶ Spec (.of K)) (R : Type u) [CommRing R]
    [Algebra K R] [IsDomain R] [Algebra.FiniteType K R] [Algebra.Smooth K R] (ψ : Spec (.of R) ⟶ W)
    (hψ : ψ ≫ h = specOver K R) (L : Pic (pullback f h)) (a b : R →ₐ[K] K) :
    fibreClass f h L (specPt b ≫ ψ) (by rw [Category.assoc, hψ, specPt_comp]) -
      fibreClass f h L (specPt a ≫ ψ) (by rw [Category.assoc, hψ, specPt_comp]) ∈
      algTrivSmSubgroup f := by
  have e := fibreClass_famMap f h (specOver K R) ψ hψ L
  apply AddSubgroup.subset_closure
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Stacks.SheafOfModules.pullbackPicardHom (famMap f h (specOver K R) ψ hψ) L, a, b,
    by rw [e, e]⟩

section Charts

variable {W : Scheme.{u}} (h : W ⟶ Spec (.of K)) [LocallyOfFiniteType h] [IsIntegral W]

/-- An affine open of a finite type integral `K`-scheme is `Spec R` for a finitely generated
`K`-domain `R`, with `ψ ≫ h = specOver K R`. -/
theorem exists_chart (U : W.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra K R) (_ : IsDomain R)
      (_ : Algebra.FiniteType K R) (ψ : Spec (.of R) ⟶ W), ψ ≫ h = specOver K R ∧
        Set.range ψ = (U : Set W) ∧ IsOpenImmersion ψ ∧ (Smooth h → Algebra.Smooth K R) := by
  let α : K →+* Γ(W, U) := ((Scheme.ΓSpecIso (.of K)).inv ≫ h.appLE ⊤ U (by simp)).hom
  letI : Algebra K Γ(W, U) := α.toAlgebra
  have hfin : RingHom.FiniteType α := by
    have h1 := HasRingHomProperty.appLE @LocallyOfFiniteType h inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
    exact RingHom.FiniteType.comp h1 (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.surjective)
  refine ⟨Γ(W, U), inferInstance, inferInstance, inferInstance, hfin, hU.fromSpec, ?_,
    hU.range_fromSpec, hU.isOpenImmersion_fromSpec, ?_⟩
  rotate_left
  · intro hsm
    have h1 := HasRingHomProperty.appLE @Smooth h hsm ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
    exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.bijective) h1
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec h (isAffineOpen_top _) hU (by simp),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, specOver, ← Spec.map_comp]
  rfl

end Charts

theorem exists_algHom_of_finiteType (K R : Type*) [Field K] [IsAlgClosed K] [CommRing R]
    [Algebra K R] [Nontrivial R] [Algebra.FiniteType K R] : Nonempty (R →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType K (R ⧸ m) := Algebra.FiniteType.trans ‹_› inferInstance
  haveI : Module.Finite K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  haveI : Algebra.IsAlgebraic K (R ⧸ m) := Algebra.IsAlgebraic.of_finite K _
  exact ⟨(IsAlgClosed.lift (R := K) (S := R ⧸ m) (M := K)).comp (Ideal.Quotient.mkₐ K m)⟩

/-- A `K`-point of `W` landing in the image of a chart lifts to a `K`-point of `Spec R`. -/
theorem exists_lift_pt {W : Scheme.{u}} (h : W ⟶ Spec (.of K)) (R : Type u) [CommRing R]
    [Algebra K R] (ψ : Spec (.of R) ⟶ W) (hψ : ψ ≫ h = specOver K R) [IsOpenImmersion ψ]
    (w : Spec (.of K) ⟶ W) (hw : w ≫ h = 𝟙 _) (hr : Set.range w ⊆ Set.range ψ) :
    ∃ a : R →ₐ[K] K, specPt a ≫ ψ = w := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift ψ w hr)
  have hfac := IsOpenImmersion.lift_fac ψ w hr
  have hcomp : IsOpenImmersion.lift ψ w hr ≫ specOver K R = 𝟙 _ := by
    rw [← hψ, ← Category.assoc, hfac, hw]
  rw [← hφ, specOver, ← Spec.map_comp] at hcomp
  have hid : CommRingCat.ofHom (algebraMap K R) ≫ φ = 𝟙 (CommRingCat.of K) :=
    Spec.map_injective (hcomp.trans (Spec.map_id _).symm)
  refine ⟨{ φ.hom with commutes' := fun x => ?_ }, ?_⟩
  · exact congrArg (fun g => g.hom x) hid
  · rw [specPt]
    convert hfac using 2
    all_goals (rw [← hφ]; rfl)

section Main

variable {W : Scheme.{u}} (h : W ⟶ Spec (.of K)) [LocallyOfFiniteType h] [IsIntegral W]

/-- Two `K`-points inside one nonempty affine open differ by an algebraically trivial class. -/
theorem fibre_sub_mem_of_affine (L : Pic (pullback f h)) (U : W.Opens) (hU : IsAffineOpen U)
    [Nonempty U] (w₁ w₂ : Spec (.of K) ⟶ W) (hw₁ : w₁ ≫ h = 𝟙 _) (hw₂ : w₂ ≫ h = 𝟙 _)
    (h₁ : Set.range w₁ ⊆ U) (h₂ : Set.range w₂ ⊆ U) :
    fibreClass f h L w₂ hw₂ - fibreClass f h L w₁ hw₁ ∈ algTrivSubgroup f := by
  obtain ⟨R, _, _, _, _, ψ, hψ, hr, hio, -⟩ := exists_chart h U hU
  obtain ⟨a, ha⟩ := exists_lift_pt h R ψ hψ w₁ hw₁ (hr ▸ h₁)
  obtain ⟨b, hb⟩ := exists_lift_pt h R ψ hψ w₂ hw₂ (hr ▸ h₂)
  subst ha hb
  exact fibre_sub_mem_of_spec f h R ψ hψ L a b

variable [IsAlgClosed K]

/-- **Connecting lemma.** For an integral finite type `K`-scheme `W`, two `K`-points give
algebraically trivial difference of fibres of any invertible sheaf on `S ×_K W`. -/
theorem fibre_sub_mem_algTriv (L : Pic (pullback f h)) (w w' : Spec (.of K) ⟶ W)
    (hw : w ≫ h = 𝟙 _) (hw' : w' ≫ h = 𝟙 _) :
    fibreClass f h L w' hw' - fibreClass f h L w hw ∈ algTrivSubgroup f := by
  classical
  have hsub : ∀ x : Spec (.of K), ∀ y : Spec (.of K), x = y := fun x y =>
    Subsingleton.elim x y
  have hrange : ∀ (v : Spec (.of K) ⟶ W) (U : W.Opens), v.base (default) ∈ U →
      Set.range v ⊆ U := by
    rintro v U hv _ ⟨x, rfl⟩
    rwa [hsub x default]
  obtain ⟨U₁, hU₁, hp₁, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 W.isBasis_affineOpens
    (show w.base default ∈ (⊤ : W.Opens) from trivial)
  obtain ⟨U₂, hU₂, hp₂, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 W.isBasis_affineOpens
    (show w'.base default ∈ (⊤ : W.Opens) from trivial)
  haveI : Nonempty U₁ := ⟨⟨_, hp₁⟩⟩
  haveI : Nonempty U₂ := ⟨⟨_, hp₂⟩⟩
  obtain ⟨q, -, hq1, hq2⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := W)) U₁ U₂
    U₁.isOpen U₂.isOpen ⟨_, trivial, hp₁⟩ ⟨_, trivial, hp₂⟩
  obtain ⟨V, hV, hqV, hVle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 W.isBasis_affineOpens
    (show q ∈ U₁ ⊓ U₂ from ⟨hq1, hq2⟩)
  haveI : Nonempty V := ⟨⟨q, hqV⟩⟩
  obtain ⟨R, _, _, _, _, ψ, hψ, hr, hio, -⟩ := exists_chart h V hV
  haveI : Nontrivial R := inferInstance
  obtain ⟨a⟩ := exists_algHom_of_finiteType K R
  have hw'' : (specPt a ≫ ψ) ≫ h = 𝟙 _ := by rw [Category.assoc, hψ, specPt_comp]
  have hrV : Set.range (specPt a ≫ ψ) ⊆ V := by
    rw [← hr]; rintro _ ⟨x, rfl⟩; exact ⟨(specPt a).base x, rfl⟩
  have e := fibre_sub_mem_of_affine f h L U₁ hU₁ w (specPt a ≫ ψ) hw hw''
    (hrange w U₁ hp₁) (hrV.trans fun x hx => (hVle hx).1)
  have e' := fibre_sub_mem_of_affine f h L U₂ hU₂ (specPt a ≫ ψ) w' hw'' hw'
    (hrV.trans fun x hx => (hVle hx).2) (hrange w' U₂ hp₂)
  have := add_mem e' e
  convert this using 1
  abel


section MainSm

variable {W : Scheme.{u}} (h : W ⟶ Spec (.of K)) [LocallyOfFiniteType h] [IsIntegral W] [Smooth h]

/-- Two `K`-points inside one nonempty affine open differ by an algebraically trivial class. -/
theorem fibre_sub_mem_of_affine_sm (L : Pic (pullback f h)) (U : W.Opens) (hU : IsAffineOpen U)
    [Nonempty U] (w₁ w₂ : Spec (.of K) ⟶ W) (hw₁ : w₁ ≫ h = 𝟙 _) (hw₂ : w₂ ≫ h = 𝟙 _)
    (h₁ : Set.range w₁ ⊆ U) (h₂ : Set.range w₂ ⊆ U) :
    fibreClass f h L w₂ hw₂ - fibreClass f h L w₁ hw₁ ∈ algTrivSmSubgroup f := by
  obtain ⟨R, _, _, _, _, ψ, hψ, hr, hio, hsm⟩ := exists_chart h U hU
  haveI : Algebra.Smooth K R := hsm inferInstance
  obtain ⟨a, ha⟩ := exists_lift_pt h R ψ hψ w₁ hw₁ (hr ▸ h₁)
  obtain ⟨b, hb⟩ := exists_lift_pt h R ψ hψ w₂ hw₂ (hr ▸ h₂)
  subst ha hb
  exact fibre_sub_mem_of_spec_sm f h R ψ hψ L a b

variable [IsAlgClosed K]

/-- **Connecting lemma.** For an integral finite type `K`-scheme `W`, two `K`-points give
algebraically trivial difference of fibres of any invertible sheaf on `S ×_K W`. -/
theorem fibre_sub_mem_algTrivSm (L : Pic (pullback f h)) (w w' : Spec (.of K) ⟶ W)
    (hw : w ≫ h = 𝟙 _) (hw' : w' ≫ h = 𝟙 _) :
    fibreClass f h L w' hw' - fibreClass f h L w hw ∈ algTrivSmSubgroup f := by
  classical
  have hsub : ∀ x : Spec (.of K), ∀ y : Spec (.of K), x = y := fun x y =>
    Subsingleton.elim x y
  have hrange : ∀ (v : Spec (.of K) ⟶ W) (U : W.Opens), v.base (default) ∈ U →
      Set.range v ⊆ U := by
    rintro v U hv _ ⟨x, rfl⟩
    rwa [hsub x default]
  obtain ⟨U₁, hU₁, hp₁, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 W.isBasis_affineOpens
    (show w.base default ∈ (⊤ : W.Opens) from trivial)
  obtain ⟨U₂, hU₂, hp₂, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 W.isBasis_affineOpens
    (show w'.base default ∈ (⊤ : W.Opens) from trivial)
  haveI : Nonempty U₁ := ⟨⟨_, hp₁⟩⟩
  haveI : Nonempty U₂ := ⟨⟨_, hp₂⟩⟩
  obtain ⟨q, -, hq1, hq2⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := W)) U₁ U₂
    U₁.isOpen U₂.isOpen ⟨_, trivial, hp₁⟩ ⟨_, trivial, hp₂⟩
  obtain ⟨V, hV, hqV, hVle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 W.isBasis_affineOpens
    (show q ∈ U₁ ⊓ U₂ from ⟨hq1, hq2⟩)
  haveI : Nonempty V := ⟨⟨q, hqV⟩⟩
  obtain ⟨R, _, _, _, _, ψ, hψ, hr, hio, hsm⟩ := exists_chart h V hV
  haveI : Algebra.Smooth K R := hsm inferInstance
  haveI : Nontrivial R := inferInstance
  obtain ⟨a⟩ := exists_algHom_of_finiteType K R
  have hw'' : (specPt a ≫ ψ) ≫ h = 𝟙 _ := by rw [Category.assoc, hψ, specPt_comp]
  have hrV : Set.range (specPt a ≫ ψ) ⊆ V := by
    rw [← hr]; rintro _ ⟨x, rfl⟩; exact ⟨(specPt a).base x, rfl⟩
  have e := fibre_sub_mem_of_affine_sm f h L U₁ hU₁ w (specPt a ≫ ψ) hw hw''
    (hrange w U₁ hp₁) (hrV.trans fun x hx => (hVle hx).1)
  have e' := fibre_sub_mem_of_affine_sm f h L U₂ hU₂ (specPt a ≫ ψ) w' hw'' hw'
    (hrV.trans fun x hx => (hVle hx).2) (hrange w' U₂ hp₂)
  have := add_mem e' e
  convert this using 1
  abel

end MainSm

end Main

end KLOS.Descent.Lnt.G3
