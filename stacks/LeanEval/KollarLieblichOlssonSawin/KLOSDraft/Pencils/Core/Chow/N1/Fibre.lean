module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Defs

set_option maxSynthPendingDepth 3

/-!
# N1.6a: functoriality of `xmap` and the fibres of `X ×_k Spec A → Spec A`

* `xmap_fst`, `xmap_comp`, `xmap_id`: compatibility of `xmap` with projections and composition;
* `xmap_surjective`: `X_Ω → X_K` is surjective for a field extension `K ⊆ Ω`;
* `xmap_res`: for a prime `s` of a `k`-algebra `A` and `κ(s)` its residue field, `X_{κ(s)} → X_A`
  is a (pre)immersion onto the fibre over `s`, an isomorphism on residue fields.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

theorem xmap_fst {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) : xmap f φ ≫ pullback.fst f (specOver k A) = pullback.fst f (specOver k B) := by
  simp [xmap]

theorem xmap_snd {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) : xmap f φ ≫ pullback.snd f (specOver k A) =
      pullback.snd f (specOver k B) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  simp [xmap]

theorem fst_xmap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) (w : XA f B) :
    pullback.fst f (specOver k A) (xmap f φ w) = pullback.fst f (specOver k B) w := by
  rw [← xmap_fst f φ]; rfl

theorem snd_xmap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) (w : XA f B) :
    pullback.snd f (specOver k A) (xmap f φ w) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) (pullback.snd f (specOver k B) w) := by
  rw [← Scheme.Hom.comp_apply, xmap_snd]; rfl

theorem xmap_id (A : Type u) [CommRing A] [Algebra k A] :
    xmap f (AlgHom.id k A) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [xmap]

theorem xmap_comp {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [CommRing C] [Algebra k C] (φ : A →ₐ[k] B) (ψ : B →ₐ[k] C) :
    xmap f (ψ.comp φ) = xmap f ψ ≫ xmap f φ := by
  apply pullback.hom_ext
  · simp [xmap]
  · simp [xmap, ← Spec.map_comp]
    rfl

theorem isPullback_xmap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) :
    IsPullback (xmap f φ) (pullback.snd f (specOver k B)) (pullback.snd f (specOver k A))
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  have h1 : IsPullback (pullback.fst f (specOver k A)) (pullback.snd f (specOver k A)) f
      (specOver k A) := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (pullback.fst f (specOver k B)) (pullback.snd f (specOver k B)) f
      (specOver k B) := IsPullback.of_hasPullback _ _
  have hcomp : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ specOver k A = specOver k B := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => φ.commutes x)
  have hout : IsPullback (xmap f φ ≫ pullback.fst f (specOver k A)) (pullback.snd f (specOver k B))
      f (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ specOver k A) := by
    rw [xmap_fst, hcomp]; exact h2
  exact IsPullback.of_right hout (xmap_snd f φ) h1

theorem surjective_specMap_field {K Ω : Type u} [Field K] [Field Ω] (ι : K →+* Ω) :
    Surjective (Spec.map (CommRingCat.ofHom ι)) := by
  exact ⟨fun q => ⟨(show ↥(Spec (CommRingCat.of Ω)) from (⊥ : PrimeSpectrum Ω)),
    Subsingleton.elim _ _⟩⟩

theorem xmap_surjective {K Ω : Type u} [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
    (ι : K →ₐ[k] Ω) : Function.Surjective (xmap f ι) := by
  have hs : Surjective (Spec.map (CommRingCat.ofHom ι.toRingHom)) :=
    surjective_specMap_field ι.toRingHom
  have := MorphismProperty.of_isPullback (P := @Surjective) (isPullback_xmap f ι).flip hs
  exact this.surj

theorem fst_surjective_aux (K : Type u) [Field K] [Algebra k K] :
    Function.Surjective (pullback.fst f (specOver k K)) := by
  have hs : Surjective (specOver k K) := surjective_specMap_field (algebraMap k K)
  have h1 : IsPullback (pullback.fst f (specOver k K)) (pullback.snd f (specOver k K)) f
      (specOver k K) := IsPullback.of_hasPullback _ _
  have := MorphismProperty.of_isPullback (P := @Surjective) h1.flip hs
  exact this.surj

/-- The residue field `κ(s)` of a prime `s` of a `k`-algebra `A`. -/
abbrev kappa (A : Type u) [CommRing A] (s : PrimeSpectrum A) : Type u := s.asIdeal.ResidueField

/-- The structure map `A → κ(s)` as a `k`-algebra map. -/
def resHom (A : Type u) [CommRing A] [Algebra k A] (s : PrimeSpectrum A) : A →ₐ[k] kappa A s :=
  IsScalarTower.toAlgHom k A _

theorem isPreimmersion_specRes (A : Type u) [CommRing A] [Algebra k A] (s : PrimeSpectrum A) :
    IsPreimmersion (Spec.map (CommRingCat.ofHom (resHom (k := k) A s).toRingHom)) := by
  refine IsPreimmersion.mk_SpecMap ?_ ?_
  · exact Topology.IsEmbedding.of_subsingleton _
  · exact Ideal.surjectiveOnStalks_residueField s.asIdeal

theorem specRes_bot (A : Type u) [CommRing A] [Algebra k A] (s : PrimeSpectrum A) :
    (Spec.map (CommRingCat.ofHom (resHom (k := k) A s).toRingHom)) (⊥ : PrimeSpectrum (kappa A s))
      = s := by
  apply PrimeSpectrum.ext
  ext x
  show (resHom (k := k) A s) x ∈ (⊥ : Ideal (kappa A s)) ↔ x ∈ s.asIdeal
  rw [Ideal.mem_bot]
  exact Ideal.algebraMap_residueField_eq_zero

theorem range_specRes (A : Type u) [CommRing A] [Algebra k A] (s : PrimeSpectrum A) :
    Set.range (Spec.map (CommRingCat.ofHom (resHom (k := k) A s).toRingHom)) =
      {(show ↥(Spec (CommRingCat.of A)) from s)} := by
  ext q
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, rfl⟩
    have hr : r = (⊥ : PrimeSpectrum (kappa A s)) := Subsingleton.elim _ _
    rw [hr]
    exact specRes_bot A s
  · intro hq
    rw [hq]
    exact ⟨(⊥ : PrimeSpectrum (kappa A s)), specRes_bot A s⟩

/-- **Fibres of `X ×_k Spec A → Spec A`** (Stacks 01KA / Mathlib `Scheme.Hom.fiberHomeo`): for a
prime `s ∈ Spec A`, `X_{κ(s)} = (X ×_k Spec A) ×_{Spec A} Spec κ(s)` is the scheme-theoretic fibre
over `s`; so `X_{κ(s)} → X_A` is an embedding onto the fibre `fibreOver s`, and it is an isomorphism
on residue fields.  (`Spec κ(s) → Spec A` is a preimmersion, a preimmersion is stable under base
change, and a preimmersion induces isomorphisms on residue fields.) -/
theorem xmap_res_fibre (A : Type u) [CommRing A] [Algebra k A] (s : PrimeSpectrum A) :
    Topology.IsEmbedding (xmap f (resHom (k := k) A s)) ∧
    Set.range (xmap f (resHom (k := k) A s)) =
      fibreOver f (specOver k A) (show ↥(Spec (CommRingCat.of A)) from s) ∧
    ∀ w, IsIso (Scheme.Hom.residueFieldMap (xmap f (resHom (k := k) A s)) w) := by
  have hbase := isPreimmersion_specRes (k := k) A s
  have hpre : IsPreimmersion (xmap f (resHom (k := k) A s)) :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) (isPullback_xmap f (resHom (k := k) A s)).flip
      hbase
  refine ⟨hpre.isEmbedding, ?_, ?_⟩
  · have h := isPullback_xmap f (resHom (k := k) A s)
    have hfst := h.isoPullback_hom_fst
    haveI : Surjective h.isoPullback.hom := inferInstance
    have hr : Set.range (xmap f (resHom (k := k) A s)) =
        Set.range (pullback.fst (pullback.snd f (specOver k A))
          (Spec.map (CommRingCat.ofHom (resHom (k := k) A s).toRingHom))) := by
      conv_lhs => rw [← hfst]
      have hc : ⇑(h.isoPullback.hom ≫ pullback.fst (pullback.snd f (specOver k A))
          (Spec.map (CommRingCat.ofHom (resHom (k := k) A s).toRingHom))) =
          ⇑(pullback.fst (pullback.snd f (specOver k A))
          (Spec.map (CommRingCat.ofHom (resHom (k := k) A s).toRingHom))) ∘ ⇑h.isoPullback.hom :=
        rfl
      rw [hc, Set.range_comp, (inferInstance : Surjective h.isoPullback.hom).surj.range_eq,
        Set.image_univ]
    rw [hr, Scheme.Pullback.range_fst, range_specRes]
    rfl
  · intro w
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(Scheme.Hom.residueFieldMap (xmap f (resHom (k := k) A s)) w).hom.injective, ?_⟩
    intro u
    obtain ⟨t, rfl⟩ : ∃ t, (Scheme.residue _ w).hom t = u :=
      IsLocalRing.residue_surjective u
    obtain ⟨t', rfl⟩ := hpre.stalkMap_surjective w t
    refine ⟨(Scheme.residue _ (xmap f (resHom (k := k) A s) w)).hom t', ?_⟩
    have := Scheme.residue_residueFieldMap (xmap f (resHom (k := k) A s)) w
    exact congrArg (fun g => g.hom t') this
