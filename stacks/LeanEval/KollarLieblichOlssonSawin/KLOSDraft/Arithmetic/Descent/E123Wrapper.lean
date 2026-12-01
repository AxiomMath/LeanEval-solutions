module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPairProof
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Choose
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Iso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Main

set_option maxSynthPendingDepth 3

/-!
# E123 wrapper for `spread_trace_pair`: pieces (1) and (4) (stubs)

(1) `exists_model`: a model `𝒜/R` of `A/K` over a finitely generated `F`-domain `R` with `Frac R = K`.
(4) `spread_trace_pair_of_spread_pair`: the Galois-equivariance bookkeeping that turns the output of
`spread_pair` (for `S = R`, `J = 𝒜`, `L = Fb`) into the conclusion of `E123.spread_trace_pair`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

/-- **(1) Model of `A/K` over a finitely generated `F`-domain.**  -/
theorem exists_model (F K : Type u) [Field F] [Field K] [Algebra F K] [Algebra.EssFiniteType F K]
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety K A] :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra F R) (_ : Algebra.FiniteType F R)
      (_ : IsDomain R) (_ : Algebra R K) (_ : IsScalarTower F R K) (_ : IsFractionRing R K)
      (𝒜 : Over (Spec (CommRingCat.of R))) (_ : GrpObj 𝒜) (_ : IsCommMonObj 𝒜)
      (_ : IsAbelianScheme 𝒜)
      (φ : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj 𝒜 ⟶ A),
      IsIso φ ∧ IsMonHom φ := by
  classical
  obtain ⟨R0, hft, hfr⟩ := exists_fg_subalgebra F K
  haveI := hft
  haveI := hfr
  haveI : IsNoetherianRing R0 := Algebra.FiniteType.isNoetherianRing F _
  obtain ⟨s, hs, H⟩ := KLOS.MordellWeil.Weak.Spreading.exists_abelianScheme_spread_general
    (R := R0) (K := K) (K' := K) A
  have hS : Submonoid.powers s ≤ nonZeroDivisors R0 :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hs
  haveI : IsDomain (Localization.Away s) := IsLocalization.isDomain_localization hS
  have hsK : IsUnit (algebraMap R0 K s) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective R0 K)).2 hs)
  letI : Algebra (Localization.Away s) K := (IsLocalization.Away.lift s hsK).toAlgebra
  haveI : IsScalarTower R0 (Localization.Away s) K :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift]
  haveI : IsScalarTower F (Localization.Away s) K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply F R0 K, IsScalarTower.algebraMap_apply R0 (Localization.Away s) K,
      ← IsScalarTower.algebraMap_apply F R0 (Localization.Away s)]
  haveI : IsFractionRing (Localization.Away s) K :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers s) _ _ hS
  haveI : Algebra.FiniteType F (Localization.Away s) := inferInstance
  obtain ⟨𝒜, i1, i2, i3, ⟨GF⟩⟩ := H (Localization.Away s)
  obtain ⟨φ, hφ⟩ := exists_iso_of_genericFibreG 𝒜 A GF
  exact ⟨Localization.Away s, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, 𝒜, i1, i2, i3, φ, hφ⟩

section Wrapper

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F]

/-- **(4) From `spread_pair` to `spread_trace_pair`.**  Data: `R, 𝒜` as in (1) (any `R`-scheme
`𝒜` with a group isomorphism `ι` of its `K'`-points with `A(K')`, compatible with automorphisms of
`K'/K`), a point pair `P'` over `R` for `(B', ·)` whose `τ` agrees with `trF τ'` under `ι`
(`hτ'`), and the conclusion `hsp` of `spread_pair` for `P'`.  Output: the conclusion of
`spread_trace_pair`. -/
theorem spread_trace_pair_of_spread_pair (Fb K' : Type u) [Field Fb] [Field K'] [Algebra F Fb]
    [IsAlgClosure F Fb] [Algebra K K'] [Algebra F K'] [Algebra Fb K'] [IsScalarTower F K K']
    [IsScalarTower F Fb K'] [CharZero K']
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety K A]
    (B' : Over (Spec (CommRingCat.of Fb))) [GrpObj B'] [IsCommMonObj B'] [IsAbelianVariety Fb B']
    (τ' : (baseChangeFun Fb K').obj B' ⟶ (baseChangeFun K K').obj A) [IsMonHom τ']
    (R : Type u) [CommRing R] [Algebra F R] [Algebra R K] [Algebra R K'] [IsScalarTower R K K']
    [IsScalarTower F R K'] [Algebra.FiniteType F R]
    (𝒜 : Over (Spec (CommRingCat.of R))) [GrpObj 𝒜] [LocallyOfFinitePresentation 𝒜.hom]
    (iot : Additive (PtsAt 𝒜 (algebraMap R K')) ≃+ Pts A K')
    (hι : ∀ (σ' : K' ≃ₐ[K] K') (x : PtsAt 𝒜 (algebraMap R K')),
      iot (Additive.ofMul (PtsAt.map 𝒜 σ'.toRingHom (by ext r; simp only [RingHom.comp_apply, AlgEquiv.toRingEquiv_toRingHom]; rw [IsScalarTower.algebraMap_apply R K K']; exact σ'.commutes _) x)) =
        Pts.map σ'.toAlgHom (iot (Additive.ofMul x)))
    (P' : PtsPairData F R 𝒜 Fb B')
    (hτ' : ∀ b : Pts B' Fb,
      iot (Additive.ofMul (P'.τ (algebraMap Fb K') (algebraMap R K')
        (by rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]) (Additive.toMul (Pts.map (Algebra.ofId Fb K') b) :
          PtsAt B' (algebraMap Fb K'))))
        = ptsBaseChange K' A (trF τ' b)) :
    ∃ (F₂ : IntermediateField F Fb), FiniteDimensional F F₂ ∧
      ∃ (B₂ : Over (Spec (CommRingCat.of F₂))) (_ : GrpObj B₂) (_ : IsCommMonObj B₂)
        (_ : IsAbelianVariety F₂ B₂) (e : Pts B₂ Fb ≃+ Pts B' Fb),
        ∀ (σ : Fb ≃ₐ[F₂] Fb) (σ' : K' ≃ₐ[K] K'),
          (∀ x, σ' (algebraMap Fb K' x) = algebraMap Fb K' (σ x)) →
          ∀ b, ptsBaseChange K' A (trF τ' (e (Pts.map σ.toAlgHom b))) =
            Pts.map σ'.toAlgHom (ptsBaseChange K' A (trF τ' (e b))) :=
  by
  classical
  haveI : Algebra.IsAlgebraic F Fb := IsAlgClosure.isAlgebraic
  haveI : LocallyOfFinitePresentation 𝒜.hom := inferInstance
  obtain ⟨k₁, hk₁, B₁, i1, i2, i3, P₁, eP, hnat, hτ⟩ := spread_pair F Fb R 𝒜 B' P'
  refine ⟨k₁, hk₁, B₁, i1, i2, i3, ?_, ?_⟩
  · exact (MulEquiv.toAdditive (eP (RingHom.id Fb)))
  · intro σ σ' hσ' b
    have hcomp : (algebraMap Fb K').comp (algebraMap F Fb) = (algebraMap R K').comp (algebraMap F R) := by
      rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
    -- key: the value of the spread pair
    have key : ∀ c : Pts B₁ Fb,
        ptsBaseChange K' A (trF τ' (MulEquiv.toAdditive (eP (RingHom.id Fb)) c)) =
          iot (Additive.ofMul (P₁.τ ((algebraMap Fb K').comp (algebraMap k₁ Fb)) (algebraMap R K')
            (by rw [RingHom.comp_assoc]; exact hcomp)
            (PtsAt.map B₁ (algebraMap Fb K') (by rfl) (Additive.toMul c)))) := by
      intro c
      have h1 := hnat (RingHom.id Fb) (algebraMap Fb K') (Additive.toMul c)
      have h2 := hτ (algebraMap Fb K') (algebraMap R K') hcomp (PtsAt.map B₁ (algebraMap Fb K') (by rfl) (Additive.toMul c))
      have h3 : (Additive.toMul (Pts.map (Algebra.ofId Fb K') (MulEquiv.toAdditive (eP (RingHom.id Fb)) c)) :
          PtsAt B' (algebraMap Fb K')) = eP (algebraMap Fb K') (PtsAt.map B₁ (algebraMap Fb K') (by rfl) (Additive.toMul c)) := h1.symm
      rw [← hτ' (MulEquiv.toAdditive (eP (RingHom.id Fb)) c), h3, h2]

    have hσk : ∀ x : k₁, σ (algebraMap k₁ Fb x) = algebraMap k₁ Fb x := fun x => σ.commutes x
    have hσ1 : σ.toRingHom.comp (algebraMap k₁ Fb) = algebraMap k₁ Fb := by
      ext x; exact hσk x
    have hθσ : (algebraMap Fb K').comp σ.toRingHom = σ'.toRingHom.comp (algebraMap Fb K') := by
      ext x; exact (hσ' x).symm
    have hθk : σ'.toRingHom.comp ((algebraMap Fb K').comp (algebraMap k₁ Fb)) =
        (algebraMap Fb K').comp (algebraMap k₁ Fb) := by
      rw [← RingHom.comp_assoc, ← hθσ, RingHom.comp_assoc, hσ1]
    have hψσ : σ'.toRingHom.comp (algebraMap R K') = algebraMap R K' := by
      ext r; rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R K K']; exact σ'.commutes _
    rw [key, key, ← hι σ']
    congr 2
    set y := Additive.toMul b with hy
    have h1 : (Additive.toMul (Pts.map σ.toAlgHom b) : PtsAt B₁ (algebraMap k₁ Fb)) =
        PtsAt.map B₁ σ.toRingHom hσ1 y := rfl
    rw [h1]
    have hn := P₁.nat ((algebraMap Fb K').comp (algebraMap k₁ Fb)) (algebraMap R K')
      (by rw [RingHom.comp_assoc]; exact hcomp) σ'.toRingHom
      ((algebraMap Fb K').comp (algebraMap k₁ Fb)) (algebraMap R K') hθk hψσ
      (by rw [RingHom.comp_assoc]; exact hcomp)
      (PtsAt.map B₁ (algebraMap Fb K') rfl y)
    refine Eq.trans ?_ hn
    congr 1
    rw [PtsAt.map_map, PtsAt.map_map]
    exact PtsAt.map_congr B₁ hθσ _ _ _

end Wrapper

end KLOS.Descent.E123

end
