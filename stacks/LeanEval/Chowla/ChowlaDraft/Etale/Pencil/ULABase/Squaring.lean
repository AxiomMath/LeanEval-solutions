module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULABase.Pushforward

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# ULA basic layer IV: retracts, smooth constant sheaves, coordinate squaring

`isUniversallyLocallyAcyclicRelative_of_retract`, `isUniversallyLocallyAcyclicRelative_const_of_smooth`,
and the finite squaring maps `coordSquare`, `coordSquareOn`.
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil

section CoordinateModel

theorem isIso_app_of_retract {C D : Type*} [Category C] [Category D] {S G : C ⥤ D} (α : S ⟶ G)
    {A A' : C} {i : A ⟶ A'} {p : A' ⟶ A} (hip : i ≫ p = 𝟙 A) (h : IsIso (α.app A')) :
    IsIso (α.app A) := by
  let ι : Arrow.mk (α.app A) ⟶ Arrow.mk (α.app A') :=
    Arrow.homMk (S.map i) (G.map i) (α.naturality i)
  let ρ : Arrow.mk (α.app A') ⟶ Arrow.mk (α.app A) :=
    Arrow.homMk (S.map p) (G.map p) (α.naturality p)
  have hr : ι ≫ ρ = 𝟙 _ := by
    ext
    · change S.map i ≫ S.map p = _
      rw [← Functor.map_comp, hip]; simp
    · change G.map i ≫ G.map p = _
      rw [← Functor.map_comp, hip]; simp
  exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _) ⟨ι, ρ, hr⟩ h

/-- **Retracts of ULA complexes are ULA**: the maps `α` are natural, and a retract of an isomorphism is an
isomorphism. -/
theorem isUniversallyLocallyAcyclicRelative_of_retract {X S : Scheme.{u}} (g : X ⟶ S)
    {K K' : smallEtaleDerivedCategory X} (i : K ⟶ K') (p : K' ⟶ K) (hip : i ≫ p = 𝟙 K)
    (h : IsUniversallyLocallyAcyclicRelative g K') : IsUniversallyLocallyAcyclicRelative g K := by
  intro S' g' B hX' hS' x t
  have hr : (smallEtaleDerivedPullbackAb (pullback.fst g g')).map i ≫
      (smallEtaleDerivedPullbackAb (pullback.fst g g')).map p = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hip, CategoryTheory.Functor.map_id]
  exact isIso_app_of_retract _ hr (h S' g' B hX' hS' x t)

/-- If `n` is invertible in all stalks of `S`, it is nonzero in the field of every geometric point. -/
theorem natCast_ne_zero_of_isUnit_stalk {S : Scheme.{u}} (Ω : Type u) [Field Ω]
    (φ : Spec (CommRingCat.of Ω) ⟶ S) (n : ℕ) (h : ∀ s : S, IsUnit (n : S.presheaf.stalk s)) :
    (n : Ω) ≠ 0 := by
  let z : Spec (CommRingCat.of Ω) := IsLocalRing.closedPoint Ω
  let e : Ω →+* (Spec (CommRingCat.of Ω)).residueField z :=
    ((Spec (CommRingCat.of Ω)).residue z).hom.comp
      (((Spec (CommRingCat.of Ω)).presheaf.germ ⊤ z trivial).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv.hom)
  intro h0
  have hu : IsUnit (n : (Spec (CommRingCat.of Ω)).residueField z) := by
    have := ((h (φ.base z)).map (φ.stalkMap z).hom).map ((Spec (CommRingCat.of Ω)).residue z).hom
    simpa using this
  have h1 : (n : (Spec (CommRingCat.of Ω)).residueField z) = 0 := by
    rw [← map_natCast e, h0, map_zero]
  rw [h1] at hu
  exact not_isUnit_zero hu

/-- **Smooth morphisms are ULA relative to the constant sheaf** (smooth base change; Stacks
`isUniversallyLocallyAcyclic_of_smooth_unconditional`, SmoothBaseChange/LocalAcyclicity/). -/
theorem isUniversallyLocallyAcyclicRelative_const_of_smooth {X S : Scheme.{u}} (g : X ⟶ S) [Smooth g]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ∀ s : S, IsUnit (ℓ : S.presheaf.stalk s)) :
    IsUniversallyLocallyAcyclicRelative g (smallEtaleConstantZModComplex X ℓ) := by
  intro S' g' B hX' hS' x t
  have hu := Stacks.EtaleCohomology.SmoothBaseChange.isUniversallyLocallyAcyclic_of_smooth_unconditional g
    S' g' B hX' hS' x ℓ (Nat.Prime.pos Fact.out) ?_ t
  · refine (NatTrans.isIso_app_iff_of_iso (vanishingCyclesFibreMap B hX' hS' (pullback.snd g g') x t)
      (smallEtaleDerivedPullbackAbConstantComplexIso (pullback.fst g g')
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))))).2 hu
  · rcases CharP.char_is_prime_or_zero x.residueField (ringChar x.residueField) with hp | h0
    · right
      refine (Nat.coprime_primes Fact.out hp).2 fun hp' => ?_
      refine natCast_ne_zero_of_isUnit_stalk x.residueField (x.hom ≫ pullback.fst g g' ≫ g) ℓ hℓ ?_
      rw [hp']; exact ringChar.Nat.cast_ringChar
    · left; exact h0

/-- The coordinatewise squaring map `π : 𝔸^r_R ⟶ 𝔸^r_R`, `x_i ↦ x_i²` (finite). -/
noncomputable def coordSquare (R : Type u) [CommRing R] (r : ℕ) :
    Spec (CommRingCat.of (MvPolynomial (Fin r) R)) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R) fun i => (MvPolynomial.X i) ^ 2).toRingHom)

/-- `π` is finite (`R[x] ⟶ R[x]`, `x_i ↦ x_i²`, makes the source a free module with basis the monomials
`∏ x_i^{ε_i}`, `ε ∈ {0,1}^r`). -/
theorem isFinite_coordSquare (R : Type u) [CommRing R] (r : ℕ) : IsFinite (coordSquare R r) := by
  unfold coordSquare
  rw [IsFinite.SpecMap_iff]
  let f : MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) R :=
    (MvPolynomial.aeval (R := R) fun i => (MvPolynomial.X i) ^ 2).toRingHom
  letI := f.toAlgebra
  show f.Finite
  classical
  have hC : ∀ a : R, algebraMap (MvPolynomial (Fin r) R) (MvPolynomial (Fin r) R) (MvPolynomial.C a) =
      MvPolynomial.C a := by
    intro a; simp [f, RingHom.algebraMap_toAlgebra]
  haveI : Algebra.IsIntegral (MvPolynomial (Fin r) R) (MvPolynomial (Fin r) R) := by
    refine ⟨fun a => ?_⟩
    induction a using MvPolynomial.induction_on with
    | C a =>
      have h := isIntegral_algebraMap (R := MvPolynomial (Fin r) R) (A := MvPolynomial (Fin r) R)
        (x := MvPolynomial.C a)
      rwa [hC] at h
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp =>
      refine hp.mul ⟨Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X i),
        Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      simp [Polynomial.eval₂_sub, f, RingHom.algebraMap_toAlgebra]
  haveI : Algebra.FiniteType (MvPolynomial (Fin r) R) (MvPolynomial (Fin r) R) := by
    refine ⟨⟨Finset.univ.image MvPolynomial.X, ?_⟩⟩
    rw [eq_top_iff]
    intro a ha; clear ha
    induction a using MvPolynomial.induction_on with
    | C a =>
      have h := Subalgebra.algebraMap_mem (Algebra.adjoin (MvPolynomial (Fin r) R)
        (↑(Finset.univ.image (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)) :
          Set (MvPolynomial (Fin r) R))) (MvPolynomial.C a)
      rwa [hC] at h
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin (by simp))
  exact Algebra.IsIntegral.finite

open scoped Classical in
/-- The squaring map of the `I`-coordinates `π_I : 𝔸^r_R ⟶ 𝔸^r_R`, `x_i ↦ x_i²` for `i ∈ I`, `x_i ↦ x_i`
otherwise (finite). -/
noncomputable def coordSquareOn (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) :
    Spec (CommRingCat.of (MvPolynomial (Fin r) R)) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R)
    fun i => if i ∈ I then (MvPolynomial.X i) ^ 2 else MvPolynomial.X i).toRingHom)

/-- `π_I` is finite. -/
theorem isFinite_coordSquareOn (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) :
    IsFinite (coordSquareOn R r I) := by
  classical
  unfold coordSquareOn
  rw [IsFinite.SpecMap_iff]
  let f : MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) R :=
    (MvPolynomial.aeval (R := R) fun i => if i ∈ I then (MvPolynomial.X i) ^ 2 else MvPolynomial.X i).toRingHom
  letI := f.toAlgebra
  show f.Finite
  have hC : ∀ a : R, algebraMap (MvPolynomial (Fin r) R) (MvPolynomial (Fin r) R) (MvPolynomial.C a) =
      MvPolynomial.C a := by
    intro a; simp [f, RingHom.algebraMap_toAlgebra]
  haveI : Algebra.IsIntegral (MvPolynomial (Fin r) R) (MvPolynomial (Fin r) R) := by
    refine ⟨fun a => ?_⟩
    induction a using MvPolynomial.induction_on with
    | C a =>
      have h := isIntegral_algebraMap (R := MvPolynomial (Fin r) R) (A := MvPolynomial (Fin r) R)
        (x := MvPolynomial.C a)
      rwa [hC] at h
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp =>
      by_cases hi : i ∈ I
      · refine hp.mul ⟨Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X i),
          Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
        simp [Polynomial.eval₂_sub, f, RingHom.algebraMap_toAlgebra, hi]
      · have h := isIntegral_algebraMap (R := MvPolynomial (Fin r) R) (A := MvPolynomial (Fin r) R)
          (x := MvPolynomial.X i)
        have e : algebraMap (MvPolynomial (Fin r) R) (MvPolynomial (Fin r) R) (MvPolynomial.X i) =
            MvPolynomial.X i := by simp [f, RingHom.algebraMap_toAlgebra, hi]
        rw [e] at h
        exact hp.mul h
  haveI : Algebra.FiniteType (MvPolynomial (Fin r) R) (MvPolynomial (Fin r) R) := by
    refine ⟨⟨Finset.univ.image MvPolynomial.X, ?_⟩⟩
    rw [eq_top_iff]
    intro a ha; clear ha
    induction a using MvPolynomial.induction_on with
    | C a =>
      have h := Subalgebra.algebraMap_mem (Algebra.adjoin (MvPolynomial (Fin r) R)
        (↑(Finset.univ.image (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)) :
          Set (MvPolynomial (Fin r) R))) (MvPolynomial.C a)
      rwa [hC] at h
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin (by simp))
  exact Algebra.IsIntegral.finite


end CoordinateModel

end ChowlaDraft.Pencil
