module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.AlgebraicGeometry.PullbackCarrier

set_option maxSynthPendingDepth 3

/-!
# C4 Core 2: helper lemmas (see `blueprint/B-AV-c4.md`, step 3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.C4

/-- A closed subset of `Spec R` containing the `k`-points of a dense set contains the generic
point. -/
theorem generic_mem_of_dense {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    [IsDomain R] (C : Set (PrimeSpectrum R)) (hC : IsClosed C) (S : Set (R →ₐ[k] k))
    (hS : ∀ f : R, f ≠ 0 → ∃ ρ ∈ S, ρ f ≠ 0)
    (hpt : ∀ ρ ∈ S, ∀ x : PrimeSpectrum k, PrimeSpectrum.comap (ρ : R →+* k) x ∈ C)
    (y : PrimeSpectrum R) (hy : y.asIdeal = ⊥) : y ∈ C := by
  by_contra hyC
  obtain ⟨_, ⟨s, rfl⟩, hys, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hyC hC.isOpen_compl
  have hs : s ≠ 0 := by
    rintro rfl
    apply hys
    simp [hy]
  obtain ⟨ρ, hρ, hρs⟩ := hS s hs
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum k) := inferInstance
  have : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  exact hsub (a := PrimeSpectrum.comap (ρ : R →+* k) x)
    (by simpa [PrimeSpectrum.mem_basicOpen, this] using hρs) (hpt ρ hρ x)

/-- A nonempty closed subset of a scheme proper over a field `K` contains a point which lifts to
any algebraically closed extension `Ω` of `K` (given by `ε`). -/
theorem exists_point_of_closed {K Ω : Type u} [Field K] [Field Ω] [IsAlgClosed Ω] (ε : K →+* Ω)
    (X : Scheme.{u}) (p : X ⟶ Spec (.of K)) [IsProper p] (Z : Set X.carrier) (hZ : IsClosed Z)
    (hne : Z.Nonempty) :
    ∃ φ : Spec (.of Ω) ⟶ X, φ ≫ p = Spec.map (CommRingCat.ofHom ε) ∧ φ.base default ∈ Z := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨x, hxZ, hx⟩ := hZ.exists_closed_singleton hne
  have hfin : IsFinite (X.fromSpecResidueField x ≫ p) := by
    rw [isClosed_singleton_iff_isClosedImmersion] at hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  let ψ : CommRingCat.of K ⟶ X.residueField x := Spec.preimage (X.fromSpecResidueField x ≫ p)
  have hψ : Spec.map ψ = X.fromSpecResidueField x ≫ p := Spec.map_preimage _
  have hint : ψ.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hψ]
    infer_instance
  letI : Algebra K (X.residueField x) := ψ.hom.toAlgebra
  letI : Algebra K Ω := ε.toAlgebra
  haveI : Algebra.IsIntegral K (X.residueField x) := ⟨hint⟩
  let ι : X.residueField x →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ X.fromSpecResidueField x, ?_, ?_⟩
  · rw [Category.assoc, ← hψ, ← Spec.map_comp]
    congr 1
    ext a
    exact ι.commutes a
  · change (X.fromSpecResidueField x).base ((Spec.map (CommRingCat.ofHom ι.toRingHom)).base
      default) ∈ Z
    rwa [X.fromSpecResidueField_apply]

theorem exists_point_of_dense_aux {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    [IsDomain R] (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) [IsProper b]
    (Z : Set (pullback (Spec.map (CommRingCat.ofHom (algebraMap k R))) b).carrier)
    (hZ : IsClosed Z)
    (S : Set (R →ₐ[k] k)) (hS : ∀ f : R, f ≠ 0 → ∃ ρ ∈ S, ρ f ≠ 0)
    (hpt : ∀ ρ ∈ S, ∃ x ∈ Z,
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) b).base x
      = (Spec.map (CommRingCat.ofHom ρ.toRingHom)).base (default : (Spec (.of k)).carrier))
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (ω : R →ₐ[k] Ω)
    (hω : Function.Injective ω) :
    ∃ (β : Spec (.of Ω) ⟶ B)
      (h : Spec.map (CommRingCat.ofHom ω.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))
        = β ≫ b ∧ True),
      (pullback.lift (Spec.map (CommRingCat.ofHom ω.toRingHom)) β h.1).base default ∈ Z := by
  let K := FractionRing R
  let g : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hcl : IsClosed ((pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) b).base '' Z) := (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) b).isClosedMap _ hZ
  have hgen : g.base default ∈ (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) b).base '' Z := by
    refine generic_mem_of_dense (k := k) (R := R) _ hcl S hS ?_ _ ?_
    · intro ρ hρ x
      obtain ⟨z, hz, hz'⟩ := hpt ρ hρ
      exact ⟨z, hz, hz'.trans (congrArg _ (Subsingleton.elim _ _))⟩
    · have key : ∀ x : PrimeSpectrum K, (PrimeSpectrum.comap (algebraMap R K) x).asIdeal = ⊥ :=
        fun x => by
          rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime x.asIdeal]
          exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
      exact key _
  obtain ⟨z, hzZ, hz⟩ := hgen
  obtain ⟨q, hq⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) b)
    default z hz.symm
  have hpr : IsProper (pullback.fst g (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R)))
    b)) := inferInstance
  obtain ⟨φ, hφ, hφZ⟩ := exists_point_of_closed (IsFractionRing.lift (A := R) (K := K)
    (g := ω.toRingHom) hω) _ (pullback.fst g (pullback.fst (Spec.map (CommRingCat.ofHom
      (algebraMap k R))) b))
    ((pullback.snd g (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) b)).base ⁻¹' Z)
    (hZ.preimage (Scheme.Hom.continuous _)) ⟨q, by simpa [hq.2] using hzZ⟩
  have hεω : (IsFractionRing.lift (A := R) (K := K) (g := ω.toRingHom) hω).comp
      (algebraMap R K) = ω.toRingHom :=
    RingHom.ext (IsFractionRing.lift_algebraMap hω)
  have hlift : φ ≫ pullback.snd g (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      b) ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) b
      = Spec.map (CommRingCat.ofHom ω.toRingHom) := by
    rw [← pullback.condition, ← Category.assoc, hφ, ← Spec.map_comp]
    congr 1
    ext a
    exact DFunLike.congr_fun hεω a
  have h1 : Spec.map (CommRingCat.ofHom ω.toRingHom) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k R)) = (φ ≫ pullback.snd g (pullback.fst (Spec.map (CommRingCat.ofHom
      (algebraMap k R))) b) ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k R))) b)
      ≫ b := by
    simp only [Category.assoc]
    rw [← pullback.condition, ← Category.assoc (pullback.snd _ _), ← Category.assoc φ, hlift]
  refine ⟨_, ⟨h1, trivial⟩, ?_⟩
  have hl : pullback.lift (Spec.map (CommRingCat.ofHom ω.toRingHom))
      (φ ≫ pullback.snd g (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) b) ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k R))) b) h1
      = φ ≫ pullback.snd g (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) b) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, hlift]
    · rw [pullback.lift_snd, Category.assoc]
  rw [hl]
  exact hφZ

end KLOS.Descent.C4

end
