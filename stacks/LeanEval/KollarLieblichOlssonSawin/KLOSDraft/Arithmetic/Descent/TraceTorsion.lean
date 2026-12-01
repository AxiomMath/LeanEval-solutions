module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceIntegral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Division.Zmul

set_option maxSynthPendingDepth 3

/-!
# Torsion sections of abelian schemes descend (N4)

Let `k` be algebraically closed of characteristic `0`, `A` a finitely generated `k`-domain and
`J` an abelian scheme over `Spec A`. The `n`-th power map on `J` is finite étale (here `n` is
invertible), and we deduce that an `n`-torsion point of `J(A ⊗ₖ Ω)` comes from a section of `J`
over `Spec A`.

## Main results
* `KLOS.Descent.isFinite_zpow_left` : multiplication by `n > 0` on an abelian scheme over a
  finite-type `k`-algebra is finite when `char k = 0`.
* `KLOS.Descent.torsion_sections_descend_proof` : `n`-torsion points over `A ⊗ₖ Ω` are
  base changes of sections of `J`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

theorem isFinite_zpow_left [CharZero k] [Algebra.FiniteType k A] (n : ℕ) (hn : 0 < n)
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] :
    IsFinite ((𝟙 J) ^ n).left := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of A)) := inferInstance
  have hu : IsUnit (((n : ℤ) : ℤ) : Γ(Spec (CommRingCat.of A), ⊤)) := by
    have hk : IsUnit ((n : ℤ) : k) :=
      isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne')
    have hA : IsUnit (((n : ℤ) : ℤ) : A) := by
      simpa using hk.map (algebraMap k A)
    simpa using hA.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  exact (Division.zmul_finite_etale_surjective J n hu).2.2

theorem finite_of_isFinite_spec {R S : CommRingCat} (φ : R ⟶ S) [IsFinite (Spec.map φ)] : φ.hom.Finite := by
  have h := ((isFinite_iff (Spec.map φ)).mp ‹_›).2 ⊤ (isAffineOpen_top (Spec R))
  have e : φ = (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom := by
    simp
  rw [e]
  simp only [CommRingCat.hom_comp]
  exact RingHom.Finite.comp (RingHom.Finite.comp (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).hom).2) h)
    (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2)

theorem toUnit_left {X : Over (Spec (CommRingCat.of A))} :
    (CartesianMonoidalCategory.toUnit X).left = X.hom := by
  have : CartesianMonoidalCategory.toUnit X = Over.homMk X.hom (by simp) := by
    apply CartesianMonoidalCategory.toUnit_unique
  rw [this]; rfl

theorem torsion_sections_descend_proof [IsAlgClosed k] [CharZero k] [IsDomain A]
    [Algebra.FiniteType k A] (Ω : Type u) [Field Ω] [Algebra k Ω]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (s : PtsAt J (baseChangeHom (k := k) (A := A) Ω)) (n : ℕ) (hn : 0 < n) (hs : s ^ n = 1) :
    ∃ g : Sections J, s = PtsAt.ofSection J (baseChangeHom (k := k) (A := A) Ω) g := by
  let m : J ⟶ J := (𝟙 J) ^ n
  haveI : IsFinite m.left := isFinite_zpow_left (k := k) n hn J
  let e : Spec (CommRingCat.of A) ⟶ J.left := (η[J]).left
  let st : Spec (CommRingCat.of (TensorProduct k A Ω)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (baseChangeHom (k := k) (A := A) Ω))
  have h1 : s ≫ m = 1 := by
    have : s ≫ (𝟙 J) ^ n = (s ≫ 𝟙 J) ^ n := MonObj.comp_pow _ _ _
    rw [Category.comp_id] at this
    exact this.trans hs
  have hs' : st ≫ e = s.left ≫ m.left := by
    have h2 := congrArg Over.Hom.left h1
    rw [Hom.one_def] at h2
    simp only [Over.comp_left] at h2
    rw [toUnit_left] at h2
    exact h2.symm
  -- the finite scheme `T = J[n]`
  haveI : IsFinite (pullback.fst e m.left) := inferInstance
  haveI : IsAffineHom (pullback.fst e m.left) := inferInstance
  haveI : IsAffine (pullback e m.left) := isAffine_of_isAffineHom (pullback.fst e m.left)
  let T := pullback e m.left
  let e' : T ≅ Spec Γ(T, ⊤) := T.isoSpec
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of A ⟶ Γ(T, ⊤),
      Spec.map φ = e'.inv ≫ pullback.fst e m.left := Spec.map_surjective _
  have hint : φ.hom.IsIntegral := by
    haveI : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
    exact (finite_of_isFinite_spec φ).to_isIntegral
  let s' : Spec (CommRingCat.of (TensorProduct k A Ω)) ⟶ T := pullback.lift st s.left hs'
  obtain ⟨χ, hχ⟩ : ∃ χ : Γ(T, ⊤) ⟶ CommRingCat.of (TensorProduct k A Ω),
      Spec.map χ = s' ≫ e'.hom := Spec.map_surjective _
  have hχφ' : φ ≫ χ = CommRingCat.ofHom (baseChangeHom (k := k) (A := A) Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hχ, hφ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact pullback.lift_fst _ _ _
  have hχφ : ∀ a : A, χ (φ a) = algebraMap A (TensorProduct k A Ω) a := fun a =>
    congrArg (fun t => t a) (congrArg CommRingCat.Hom.hom hχφ')
  -- integrality
  have hdescent : ∀ x : Γ(T, ⊤), ∃ r : A, χ x = algebraMap A (TensorProduct k A Ω) r := by
    intro x
    obtain ⟨p, hp, hpx⟩ := hint x
    apply integral_tensor (k := k) (A := A) (Ω := Ω)
    refine ⟨p, hp, ?_⟩
    have := Polynomial.hom_eval₂ p φ.hom χ.hom x
    have h2 : χ.hom.comp φ.hom = algebraMap A (TensorProduct k A Ω) := by
      ext a; exact hχφ a
    rw [h2, hpx, map_zero] at this
    exact this.symm
  have hinj : Function.Injective (baseChangeHom (k := k) (A := A) Ω) :=
    Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := A) (B := Ω)
      (algebraMap k Ω).injective
  choose r hr using hdescent
  let χ' : Γ(T, ⊤) →+* A :=
    { toFun := r
      map_one' := hinj (by rw [← hr, map_one, map_one])
      map_mul' := fun x y => hinj (by rw [← hr, map_mul, map_mul, hr, hr])
      map_zero' := hinj (by rw [← hr, map_zero, map_zero])
      map_add' := fun x y => hinj (by rw [← hr, map_add, map_add, hr, hr]) }
  have hχ'χ : ∀ x, χ x = algebraMap A (TensorProduct k A Ω) (χ' x) := hr
  have hχ'φ : ∀ a, χ' (φ a) = a := fun a =>
    hinj (by rw [← hχ'χ, hχφ])
  have hη : e ≫ J.hom = 𝟙 _ := by
    exact Over.w (η[J])
  have hsnd : pullback.snd e m.left ≫ J.hom = pullback.fst e m.left := by
    have h1 : m.left ≫ J.hom = J.hom := by simpa using Over.w m
    calc pullback.snd e m.left ≫ J.hom = pullback.snd e m.left ≫ m.left ≫ J.hom := by rw [h1]
      _ = pullback.fst e m.left ≫ e ≫ J.hom := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc]
      _ = _ := by rw [hη, Category.comp_id]
  have hφχ' : φ ≫ CommRingCat.ofHom χ' = 𝟙 _ := by
    apply CommRingCat.hom_ext
    ext a
    exact hχ'φ a
  let gl : Spec (CommRingCat.of A) ⟶ J.left :=
    Spec.map (CommRingCat.ofHom χ') ≫ e'.inv ≫ pullback.snd e m.left
  have hgl : gl ≫ J.hom = 𝟙 _ := by
    simp only [gl, Category.assoc, hsnd]
    rw [← hφ, ← Spec.map_comp, hφχ', Spec.map_id]
  refine ⟨Over.homMk gl hgl, ?_⟩
  apply Over.OverMorphism.ext
  simp only [PtsAt.ofSection, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, Over.homMk_left]
  rw [toUnit_left]
  have h5 : s.left = s' ≫ pullback.snd e m.left := (pullback.lift_snd _ _ _).symm
  have h6 : Spec.map χ = st ≫ Spec.map (CommRingCat.ofHom χ') := by
    rw [show χ = CommRingCat.ofHom χ' ≫ CommRingCat.ofHom (baseChangeHom (k := k) (A := A) Ω) from ?_]
    · rw [Spec.map_comp]
    · apply CommRingCat.hom_ext
      ext x
      exact hχ'χ x
  have h7 : s' = Spec.map χ ≫ e'.inv := by
    rw [hχ]; simp
  rw [h5, h7, h6]
  simp [gl, st, Category.assoc]

end KLOS.Descent
end
