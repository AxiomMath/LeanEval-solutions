module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.BaseChangeFibreAlg
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementBaseChange
public import StacksFrontier.AlgebraicGeometry.ResidueFieldAffineChart.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The fibre of a base change `U' = U ×_{𝔽_p} 𝔽_{p²}` over a point
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology TensorProduct

namespace DirichletWeylBound.CharSum.NoStableLine

theorem fromSpecResidueField_comp_eq {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (x : X) :
    X.fromSpecResidueField x ≫ f = Spec.map (fieldToResidue f x) := by
  have h : f = X.toSpecΓ ≫ Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv := by
    rw [← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  conv_lhs => rw [h]
  rw [Scheme.fromSpecResidueField, Category.assoc, ← Category.assoc (X.fromSpecStalk x) X.toSpecΓ,
    Scheme.fromSpecStalk_toSpecΓ]
  simp only [← Spec.map_comp]
  rfl

variable {p : ℕ} [Fact p.Prime] {U U' : Scheme.{0}} {f : U ⟶ Spec (.of (ZMod p))}
  {f' : U' ⟶ Spec (.of (GaloisField p 2))} {g : U' ⟶ U}

/-- The base change square `Spec (κ ⊗ 𝔽_{p²}) → U'`. -/
theorem exists_fibre_pullback
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2)))))
    (κ : Type) [Field κ] [Algebra (ZMod p) κ] (e : Spec (.of κ) ⟶ U)
    (he : e ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) κ))) :
    ∃ (ψ : Spec (CommRingCat.of (TA p κ)) ⟶ U') (q : Spec (CommRingCat.of (TA p κ)) ⟶ Spec (.of κ)),
      IsPullback ψ q g e := by
  have sqA := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct (ZMod p) κ (GaloisField p 2))
  have w : (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ e) ≫ f =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom : GaloisField p 2 →+* TA p κ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))) := by
    rw [Category.assoc, he]
    exact sqA.w
  refine ⟨hg.lift _ _ w, Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom), ?_⟩
  have hs : IsPullback (hg.lift _ _ w ≫ f')
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))))
      (e ≫ f) := by
    rw [hg.lift_snd, he]
    exact sqA.flip
  exact IsPullback.of_right hs (hg.lift_fst _ _ w) hg.flip

theorem residueFieldMap_bijective_of_isPreimmersion {X Y : Scheme.{0}} (ψ : X ⟶ Y)
    [IsPreimmersion ψ] (z : X) : Function.Bijective (ψ.residueFieldMap z) := by
  refine ⟨(ψ.residueFieldMap z).hom.injective, ?_⟩
  intro a
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective a
  obtain ⟨t, rfl⟩ := ψ.stalkMap_surjective z s
  refine ⟨Y.residue (ψ z) t, ?_⟩
  exact congr($(Scheme.residue_residueFieldMap ψ z) t)

theorem natCard_residueField_of_isPreimmersion {X Y : Scheme.{0}} (ψ : X ⟶ Y)
    [IsPreimmersion ψ] (z : X) :
    Nat.card (X.residueField z) = Nat.card (Y.residueField (ψ z)) :=
  (Nat.card_congr (Equiv.ofBijective _ (residueFieldMap_bijective_of_isPreimmersion ψ z))).symm

theorem natCard_residueField_Spec {R : Type} [CommRing R] (z : PrimeSpectrum R)
    [z.asIdeal.IsMaximal] :
    Nat.card ((Spec (CommRingCat.of R)).residueField z) = Nat.card (R ⧸ z.asIdeal) :=
  (Nat.card_congr (Scheme.Spec.residueFieldIso (.of R) z).commRingCatIsoToRingEquiv.toEquiv).trans
    (Nat.card_congr
      (Equiv.ofBijective _ z.asIdeal.bijective_algebraMap_quotient_residueField).symm)

theorem locallyOfFiniteType_of_isBC
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p
        2))))) :
    LocallyOfFiniteType g := by
  have : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2)))) := inferInstance
  exact MorphismProperty.of_isPullback hg.flip this

/-- **The fibre of the base change over a point** (generic form): `e : Spec κ → U` a preimmersion
with image `{y}` and `κ` a finite `𝔽_p`-algebra field. -/
theorem fibre_structure_aux [LocallyOfFiniteType f]
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2)))))
    (κ : Type) [Field κ] [Algebra (ZMod p) κ] [Finite κ] (e : Spec (.of κ) ⟶ U)
    [IsPreimmersion e] (y : U) (hrange : Set.range e.base = {y})
    (he : e ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) κ))) :
    ∃ s : Finset U', (∀ y', y' ∈ s ↔ g.base y' = y) ∧ (∀ y' ∈ s, IsClosed ({y'} : Set U')) ∧
      (2 ∣ Module.finrank (ZMod p) κ → s.card = 2 ∧
        ∀ y' ∈ s, Nat.card (U'.residueField y') = Nat.card κ) ∧
      (¬ 2 ∣ Module.finrank (ZMod p) κ → s.card = 1 ∧
        ∀ y' ∈ s, Nat.card (U'.residueField y') = Nat.card κ ^ 2) := by
  classical
  obtain ⟨ψ, q, hψ⟩ := exists_fibre_pullback hg κ e he
  haveI : IsPreimmersion ψ := MorphismProperty.of_isPullback hψ.flip inferInstance
  haveI : LocallyOfFiniteType g := locallyOfFiniteType_of_isBC hg
  have hψg : ∀ z, g.base (ψ.base z) = y := by
    intro z
    have h1 : g.base (ψ.base z) = e.base (q.base z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hψ.w]
    rw [h1]
    have := Set.mem_range_self (f := e.base) (q.base z)
    rw [hrange] at this
    exact this
  have hψs : ∀ y', g.base y' = y → ∃ z, ψ.base z = y' := by
    intro y' hy'
    have hy : y ∈ Set.range e.base := by rw [hrange]; rfl
    obtain ⟨pt, hpt⟩ := hy
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hψ y' pt (by rw [hy', hpt])
    exact ⟨z, hz⟩
  have hcardκ : ∀ z : PrimeSpectrum (TA p κ), Nat.card (U'.residueField (ψ.base z)) =
      Nat.card κ ^ Module.finrank κ (TA p κ ⧸ z.asIdeal) := by
    intro z
    haveI := TA_isMaximal z.asIdeal
    rw [← natCard_residueField_of_isPreimmersion ψ z, natCard_residueField_Spec z]
    exact Module.natCard_eq_pow_finrank (K := κ) (V := TA p κ ⧸ z.asIdeal)
  have hclosed : ∀ z : PrimeSpectrum (TA p κ), IsClosed ({ψ.base z} : Set U') := by
    intro z
    haveI : Finite (U'.residueField (ψ.base z)) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hcardκ z]
      exact (pow_pos Nat.card_pos _).ne'
    exact isClosed_singleton_of_module_finite_residueField (g ≫ f) (ψ.base z)
      (by
        letI := ((Scheme.ΓSpecIso (CommRingCat.of (ZMod p))).inv ≫ (g ≫ f).appTop ≫
          U'.Γevaluation (ψ.base z)).hom.toAlgebra
        exact Module.Finite.of_finite)
  have hinj : Function.Injective ψ.base := (IsPreimmersion.isEmbedding ψ).injective
  have core : ∀ n m : ℕ, n ≠ 0 → Nat.card (PrimeSpectrum (TA p κ)) = n →
      (∀ P : PrimeSpectrum (TA p κ), Module.finrank κ (TA p κ ⧸ P.asIdeal) = m) →
      ∃ s : Finset U', (∀ y', y' ∈ s ↔ g.base y' = y) ∧ (∀ y' ∈ s, IsClosed ({y'} : Set U')) ∧
        s.card = n ∧ ∀ y' ∈ s, Nat.card (U'.residueField y') = Nat.card κ ^ m := by
    intro n m hn hcard hm
    haveI : Finite (PrimeSpectrum (TA p κ)) := Nat.finite_of_card_ne_zero (hcard ▸ hn)
    haveI := Fintype.ofFinite (PrimeSpectrum (TA p κ))
    refine ⟨Finset.univ.image (fun z : PrimeSpectrum (TA p κ) => ψ.base z), ?_, ?_, ?_, ?_⟩
    · intro y'
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, rfl⟩; exact hψg z
      · intro h; exact hψs y' h
    · intro y' hy'
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy'
      exact hclosed z
    · rw [Finset.card_image_of_injective _ (f := fun z : PrimeSpectrum (TA p κ) => ψ.base z) hinj,
        Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
    · intro y' hy'
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy'
      rw [hcardκ z, hm z]
  by_cases hd : 2 ∣ Module.finrank (ZMod p) κ
  · obtain ⟨h1, h2⟩ := TA_even hd
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := core 2 1 (by norm_num) h1 h2
    exact ⟨s, hs1, hs2, fun _ => ⟨hs3, fun y' hy' => by simpa using hs4 y' hy'⟩,
      fun h => absurd hd h⟩
  · obtain ⟨h1, h2⟩ := TA_odd hd
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := core 1 2 (by norm_num) h1 h2
    exact ⟨s, hs1, hs2, fun h => absurd h hd, fun _ => ⟨hs3, hs4⟩⟩

/-- A residue extension of finite fields is determined by cardinalities. -/
theorem residueFieldMapDegree_eq_of_natCard {X X' : Scheme.{0}} [ConnectedSpace X]
    [ConnectedSpace X'] (g : X' ⟶ X) (y' : closedPoints X')
    [Finite (X.residueField (g.base y'.1))] [Finite (X'.residueField y'.1)] (m : ℕ)
    (hq : 1 < Nat.card (X.residueField (g.base y'.1)))
    (h : Nat.card (X'.residueField y'.1) = Nat.card (X.residueField (g.base y'.1)) ^ m) :
    residueFieldMapDegree g y' = m := by
  unfold residueFieldMapDegree
  letI := (g.residueFieldMap y'.1).hom.toAlgebra
  haveI : Module.Finite (X.residueField (g.base y'.1)) (X'.residueField y'.1) :=
    Module.Finite.of_finite
  have h2 := Module.natCard_eq_pow_finrank (K := X.residueField (g.base y'.1))
    (V := X'.residueField y'.1)
  rw [h] at h2
  exact (Nat.pow_right_injective hq h2.symm)

end DirichletWeylBound.CharSum.NoStableLine
