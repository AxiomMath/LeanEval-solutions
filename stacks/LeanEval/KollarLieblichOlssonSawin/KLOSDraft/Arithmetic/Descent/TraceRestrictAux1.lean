module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric

set_option maxSynthPendingDepth 3

/-!
# Restriction of group-scheme data: auxiliary lemmas (1)

Small auxiliary results used when restricting abelian-scheme data to an open of the base: natural
transformations between monoidal functors are monoid homomorphisms on group objects, the
`eqToHom` between pullbacks along equal maps is a monoid homomorphism, finiteness is preserved
when restricting a pullback square to the preimage of an open, and an injective ring map has
nonempty preimage on spectra.

## Main results
* `KLOS.Descent.isMonHom_natTrans_app` : components of monoidal natural transformations are
  monoid homomorphisms.
* `KLOS.Descent.isFinite_restrict_of_isPullback` : finiteness over an open passes to the base
  change restricted over the preimage of that open.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] [Algebra k R₁]
  [Algebra k R₂] [IsDomain R₁] [IsDomain R₂]

theorem isMonHom_natTrans_app {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G)
    (B : C) [GrpObj B] : IsMonHom (α.app B) :=
  ((Functor.mapGrpNatTrans α).app (Grp.mk B)).hom.isMonHom_hom

theorem isMonHom_eqToHom_pullback {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (B : Over Y) [GrpObj B] :
    IsMonHom (eqToHom (congrArg (fun g => (Over.pullback g).obj B) h)) := by
  subst h
  exact inferInstanceAs (IsMonHom (𝟙 _))

theorem isFinite_restrict_of_isPullback {X' X J' J : Scheme.{u}} {a : X' ⟶ X} {f' : X' ⟶ J'}
    {f : X ⟶ J} {g : J' ⟶ J} (h : IsPullback a f' f g) (V : J.Opens)
    (hf : IsFinite (f ∣_ V)) : IsFinite (f' ∣_ g ⁻¹ᵁ V) := by
  set U' : J'.Opens := g ⁻¹ᵁ V with hU'
  set P' : X'.Opens := f' ⁻¹ᵁ U' with hP'
  set P : X.Opens := f ⁻¹ᵁ V with hP
  have sqa : IsPullback P'.ι (f' ∣_ U') f' U'.ι := (isPullback_morphismRestrict f' U').flip
  have sqb : IsPullback P.ι (f ∣_ V) f V.ι := (isPullback_morphismRestrict f V).flip
  have outer : IsPullback (P'.ι ≫ a) (f' ∣_ U') f (U'.ι ≫ g) := sqa.paste_horiz h
  have hr1 : Set.range (U'.ι ≫ g) ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact z.2
  obtain ⟨gV, hgV⟩ : ∃ l, l ≫ V.ι = U'.ι ≫ g :=
    ⟨IsOpenImmersion.lift V.ι _ hr1, IsOpenImmersion.lift_fac _ _ _⟩
  have hr2 : Set.range (P'.ι ≫ a) ⊆ Set.range P.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show f (a (P'.ι z)) ∈ V
    have := congrArg (fun φ => φ (P'.ι z)) h.w
    simp only [Scheme.Hom.comp_apply] at this
    rw [this]
    exact z.2
  obtain ⟨r, hr⟩ : ∃ l, l ≫ P.ι = P'.ι ≫ a :=
    ⟨IsOpenImmersion.lift P.ι _ hr2, IsOpenImmersion.lift_fac _ _ _⟩
  have hw : r ≫ (f ∣_ V) = (f' ∣_ U') ≫ gV := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, hgV, ← sqb.w, ← Category.assoc, hr,
      Category.assoc, h.w, ← Category.assoc, sqa.w, Category.assoc]
  have sq3 : IsPullback r (f' ∣_ U') (f ∣_ V) gV := by
    refine IsPullback.of_right ?_ hw sqb
    rw [hr, hgV]
    exact outer
  exact MorphismProperty.of_isPullback sq3 (P := @IsFinite) hf

theorem preimage_nonempty_of_injective {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (W : (Spec (CommRingCat.of A)).Opens) (hW : Nonempty W) :
    Nonempty (Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ W) := by
  have hd : DenseRange (PrimeSpectrum.comap f) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    rw [(RingHom.injective_iff_ker_eq_bot f).1 hf]
    exact bot_le
  obtain ⟨⟨x, hx⟩⟩ := hW
  obtain ⟨y, hy⟩ := hd.exists_mem_open W.isOpen ⟨x, hx⟩
  exact ⟨⟨y, hy⟩⟩

end KLOS.Descent
end
