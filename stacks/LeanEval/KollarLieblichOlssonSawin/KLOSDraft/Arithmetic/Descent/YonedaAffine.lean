module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.CategoryTheory.Yoneda

set_option maxSynthPendingDepth 3

/-!
# Morphisms of schemes from natural transformations of the functors of points on affines
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent

/-- A natural family of maps `Hom(T, P) → Hom(T, Q)` for affine `T` is induced by a unique
morphism `P ⟶ Q`. -/
theorem exists_hom_of_affine_natTrans {P Q : Scheme.{u}}
    (η : ∀ {T : Scheme.{u}} [IsAffine T], (T ⟶ P) → (T ⟶ Q))
    (nat : ∀ {T T' : Scheme.{u}} [IsAffine T] [IsAffine T'] (u : T' ⟶ T) (x : T ⟶ P),
      η (u ≫ x) = u ≫ η x) :
    ∃ ρ : P ⟶ Q, ∀ {T : Scheme.{u}} [IsAffine T] (x : T ⟶ P), x ≫ ρ = η x := by
  -- agreement on overlaps
  let 𝒰 := P.affineCover
  have hglue : ∀ x y : 𝒰.I₀, pullback.fst (𝒰.f x) (𝒰.f y) ≫ η (𝒰.f x) =
      pullback.snd (𝒰.f x) (𝒰.f y) ≫ η (𝒰.f y) := by
    intro x y
    refine (pullback (𝒰.f x) (𝒰.f y)).affineCover.hom_ext _ _ fun v => ?_
    haveI : IsAffine ((pullback (𝒰.f x) (𝒰.f y)).affineCover.X v) := inferInstance
    rw [← Category.assoc, ← Category.assoc, ← nat, ← nat, Category.assoc, Category.assoc,
      pullback.condition]
  refine ⟨𝒰.glueMorphisms (fun x => η (𝒰.f x)) hglue, ?_⟩
  intro T _ x
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ x) _ _ fun (i : 𝒰.I₀) => ?_
  show pullback.fst x (𝒰.f i) ≫ x ≫ _ = pullback.fst x (𝒰.f i) ≫ η x
  refine (pullback x (𝒰.f i)).affineCover.hom_ext _ _ fun v => ?_
  haveI : IsAffine ((pullback x (𝒰.f i)).affineCover.X v) := inferInstance
  set ρ := Scheme.Cover.glueMorphisms 𝒰 (fun x ↦ η (𝒰.f x)) hglue with hρdef
  have hρ : 𝒰.f i ≫ ρ = η (𝒰.f i) := Scheme.Cover.ι_glueMorphisms 𝒰 _ hglue i
  set v' := (pullback x (𝒰.f i)).affineCover.f v
  have h1 : v' ≫ pullback.fst x (𝒰.f i) ≫ x = v' ≫ pullback.snd x (𝒰.f i) ≫ 𝒰.f i := by
    rw [pullback.condition]
  have h2 := nat (v' ≫ pullback.fst x (𝒰.f i)) x
  have h3 := nat (v' ≫ pullback.snd x (𝒰.f i)) (𝒰.f i)
  simp only [Category.assoc] at h1 h2 h3 ⊢
  have e := congrArg (· ≫ ρ) h1
  simp only [Category.assoc] at e
  rw [e, hρ, ← h3, ← h1, h2]

/-- Variant of `exists_hom_of_affine_natTrans` with test objects `Spec R`. -/
theorem exists_hom_of_ring_natTrans {P Q : Scheme.{u}}
    (η : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ P) → (Spec (CommRingCat.of R) ⟶ Q))
    (nat : ∀ {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')
      (x : Spec (CommRingCat.of R) ⟶ P),
      η R' (Spec.map (CommRingCat.ofHom φ) ≫ x) = Spec.map (CommRingCat.ofHom φ) ≫ η R x) :
    ∃ ρ : P ⟶ Q, ∀ (R : Type u) [CommRing R] (x : Spec (CommRingCat.of R) ⟶ P), x ≫ ρ = η R x := by
  let η' : ∀ {T : Scheme.{u}} [IsAffine T], (T ⟶ P) → (T ⟶ Q) := fun {T} _ x =>
    T.isoSpec.hom ≫ η Γ(T, ⊤) (T.isoSpec.inv ≫ x)
  have nat' : ∀ {T T' : Scheme.{u}} [IsAffine T] [IsAffine T'] (u : T' ⟶ T) (x : T ⟶ P),
      η' (u ≫ x) = u ≫ η' x := by
    intro T T' _ _ u x
    let φ : Γ(T, ⊤) ⟶ Γ(T', ⊤) := Spec.preimage (T'.isoSpec.inv ≫ u ≫ T.isoSpec.hom)
    have hφ : Spec.map φ = T'.isoSpec.inv ≫ u ≫ T.isoSpec.hom := Spec.map_preimage _
    have h1 : T'.isoSpec.inv ≫ u ≫ x = Spec.map φ ≫ T.isoSpec.inv ≫ x := by
      rw [hφ]; simp
    show T'.isoSpec.hom ≫ η Γ(T', ⊤) (T'.isoSpec.inv ≫ u ≫ x) =
      u ≫ T.isoSpec.hom ≫ η Γ(T, ⊤) (T.isoSpec.inv ≫ x)
    rw [h1]
    have := nat φ.hom (T.isoSpec.inv ≫ x)
    have e : Spec.map (CommRingCat.ofHom φ.hom) = Spec.map φ := rfl
    rw [e] at this
    rw [this, ← Category.assoc, ← Category.assoc, hφ]
    simp
  obtain ⟨ρ, hρ⟩ := exists_hom_of_affine_natTrans η' nat'
  refine ⟨ρ, fun R _ x => ?_⟩
  rw [hρ]
  show (Spec (CommRingCat.of R)).isoSpec.hom ≫ η Γ(Spec (CommRingCat.of R), ⊤) _ = _
  let ψ : CommRingCat.of R ⟶ Γ(Spec (CommRingCat.of R), ⊤) :=
    Spec.preimage (Spec (CommRingCat.of R)).isoSpec.inv
  have hψ : Spec.map ψ = (Spec (CommRingCat.of R)).isoSpec.inv := Spec.map_preimage _
  have := nat ψ.hom x
  have e : Spec.map (CommRingCat.ofHom ψ.hom) = Spec.map ψ := rfl
  rw [e, hψ] at this
  rw [this, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

theorem hom_ext_affine {P Q : Scheme.{u}} (f g : P ⟶ Q)
    (h : ∀ {T : Scheme.{u}} [IsAffine T] (x : T ⟶ P), x ≫ f = x ≫ g) : f = g :=
  P.affineCover.hom_ext _ _ fun _ => h _

/-- Over a base `S`: a family of maps `Hom_S(T, X) → Hom_S(T, Y)`, natural in affine `T`, is induced
by a morphism `X ⟶ Y` over `S`. -/
theorem exists_overHom_of_natTrans {S : Scheme.{u}} {X Y : Over S}
    (η : ∀ {T : Scheme.{u}} [IsAffine T] (t : T ⟶ S), (Over.mk t ⟶ X) → (Over.mk t ⟶ Y))
    (nat : ∀ {T T' : Scheme.{u}} [IsAffine T] [IsAffine T'] (t : T ⟶ S) (t' : T' ⟶ S)
      (u : T' ⟶ T) (hu : u ≫ t = t') (x : Over.mk t ⟶ X),
      η t' (Over.homMk (U := Over.mk t') (V := Over.mk t) u hu ≫ x) =
        Over.homMk (U := Over.mk t') (V := Over.mk t) u hu ≫ η t x) :
    ∃ ρ : X ⟶ Y, ∀ {T : Scheme.{u}} [IsAffine T] (x₀ : T ⟶ X.left),
      x₀ ≫ ρ.left = (η (x₀ ≫ X.hom) (Over.homMk x₀ rfl)).left := by
  obtain ⟨ρ, hρ⟩ := exists_hom_of_affine_natTrans (P := X.left) (Q := Y.left)
    (fun {T} _ x₀ => (η (x₀ ≫ X.hom) (Over.homMk x₀ rfl)).left) (by
      intro T T' _ _ u x
      have := congrArg (fun m => m.left)
        (nat (x ≫ X.hom) ((u ≫ x) ≫ X.hom) u (Category.assoc _ _ _).symm (Over.homMk x rfl))
      exact this)
  have hw : ρ ≫ Y.hom = X.hom := by
    refine hom_ext_affine _ _ fun {T} _ x => ?_
    rw [← Category.assoc, hρ]
    exact Over.w (η (x ≫ X.hom) (Over.homMk x rfl))
  exact ⟨Over.homMk ρ hw, fun x₀ => hρ x₀⟩

theorem hom_ext_ring {P Q : Scheme.{u}} (f g : P ⟶ Q)
    (h : ∀ (R : Type u) [CommRing R] (x : Spec (CommRingCat.of R) ⟶ P), x ≫ f = x ≫ g) : f = g := by
  refine hom_ext_affine f g fun {T} _ x => ?_
  have := h Γ(T, ⊤) (T.isoSpec.inv ≫ x)
  have h2 := congrArg (fun m => T.isoSpec.hom ≫ m) this
  simpa using h2

end KLOS.Descent
end
