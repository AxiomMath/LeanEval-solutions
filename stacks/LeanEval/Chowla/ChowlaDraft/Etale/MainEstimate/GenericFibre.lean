module

public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Family
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.SpecialFibre
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafTransport

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# N1-data, d6: the geometric generic fibre

Proper base change: `H^i(X_η̄, K) = (R^iπ_*K₀)_{σ(η̄)}`; the image of `η̄` and the monic point `(0, 1)` lie in the
connected good open `V` (`Pencil.exists_goodOpen`), and the specialization isomorphisms on `V`
(`Pencil.pencil_isIso_specialization`, `Pencil.pencil_fibre_cohomology_iso`) give
`≅ H^i(fibre over (0,1))`, which is `Kummer.Hc (fibrePoly (rootsNorm αs t) 1)` (as in d5 with `f = 0`, `c = 1`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace LocalModel
namespace PencilData

open Kummer

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- Transport of `H^i` along an isomorphism of schemes `e : Y ≅ Y'`: `H^i(Y, e⁻¹ M) ≃ H^i(Y', M)`. -/
theorem nonempty_cohomologyGroup_pullback_iso {Y Y' : Scheme.{u}} (e : Y ≅ Y')
    (M : smallEtaleDerivedCategory Y') (i : ℤ) :
    Nonempty (VanishingCycles.cohomologyGroup Y ((smallEtaleDerivedPullbackAb e.hom).obj M) i ≃+
      VanishingCycles.cohomologyGroup Y' M i) := by
  haveI : IsIso e.hom := inferInstance
  haveI := isIso_smallEtaleDerivedGlobalSectionsRestriction e.hom
  exact ⟨(((DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
    (asIso ((smallEtaleDerivedGlobalSectionsRestriction e.hom).app M))).addCommGroupIsoToAddEquiv).symm⟩

/-- Pseudo-functoriality of the derived pullback on cohomology groups:
`H^i(Y, (a ≫ b)⁻¹ M) ≃ H^i(Y, a⁻¹ b⁻¹ M)`. -/
theorem nonempty_cohomologyGroup_pullback_comp {Y Y' Y'' : Scheme.{u}} (a : Y ⟶ Y') (b : Y' ⟶ Y'')
    (M : smallEtaleDerivedCategory Y'') (i : ℤ) :
    Nonempty (VanishingCycles.cohomologyGroup Y ((smallEtaleDerivedPullbackAb (a ≫ b)).obj M) i ≃+
      VanishingCycles.cohomologyGroup Y ((smallEtaleDerivedPullbackAb a).obj
        ((smallEtaleDerivedPullbackAb b).obj M)) i) := by
  refine ⟨((DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
    ((smallEtaleDerivedGlobalSections Y).mapIso
      ((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso a b)).app M).symm)
      ).addCommGroupIsoToAddEquiv⟩

/-- An isomorphism of `RΓ`'s induces an isomorphism of cohomology groups. -/
theorem nonempty_cohomologyGroup_of_iso {Y Y' : Scheme.{u}} {M : smallEtaleDerivedCategory Y}
    {N : smallEtaleDerivedCategory Y'}
    (e : (smallEtaleDerivedGlobalSections Y).obj M ≅ (smallEtaleDerivedGlobalSections Y').obj N)
    (i : ℤ) :
    Nonempty (VanishingCycles.cohomologyGroup Y M i ≃+ VanishingCycles.cohomologyGroup Y' N i) :=
  ⟨((DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso e).addCommGroupIsoToAddEquiv⟩

variable (k) [DecidableEq k]

/-- **(d6-a.)** There is a good open `V ⊂ 𝔸²` of the pencil containing the image of the geometric
generic point `η̄ ⟶ S ⟶ 𝔸¹ ⟶ 𝔸²`, `c ↦ (1, c)`. Proof: for any good open `V` (`Pencil.exists_goodOpen`),
`V ∩ {c₁ = 1}` is a nonempty open subset of the irreducible line `{c₁ = 1}` (it contains `(1, c)` for all but
finitely many `c`, because the bad locus is a finite union of lines through `0`, `exists_finset_lines_goodLocus`),
hence contains its generic point, which is the image of `η̄`. -/
theorem exists_goodOpen_baseη (αs : Multiset k) (hnd : αs.Nodup) (f : Polynomial k) (t : ℕ) :
    ∃ V : (Pencil.pencilBase k).Opens, Pencil.IsGoodOpen k f (gOf k αs) t V ∧
      ∀ p : baseT k, baseToPencilBase k (baseη k p) ∈ V := by
  have hg : gOf k αs ≠ 0 :=
    (Polynomial.monic_multiset_prod_of_monic _ _ (fun α _ => Polynomial.monic_X_sub_C α)).ne_zero
  obtain ⟨V, hV⟩ := Pencil.exists_goodOpen k f (gOf k αs) t hg
  refine ⟨V, hV, fun p => ?_⟩
  -- a good parameter `(1, c)`
  obtain ⟨s, hs⟩ := Pencil.exists_finset_lines_goodLocus f hg t
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (s.image fun v : k × k => v.2 / v.1)
  have hgood : ((1 : k), c) ∈ Pencil.goodLocus f (gOf k αs) t := by
    have h10 : ((1 : k), c) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    refine (hs _ h10).2 fun v hv μ hμ => hc (Finset.mem_image.2 ⟨v, hv, ?_⟩)
    have h1 : (1 : k) = μ * v.1 := congrArg Prod.fst hμ
    have h2 : c = μ * v.2 := congrArg Prod.snd hμ
    have hv1 : v.1 ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact one_ne_zero h1
    rw [h2]; field_simp; linear_combination v.2 * h1
  -- the preimage of `V` under `σ` is a nonempty open of the line
  let U : (affLine k).Opens := (sigma k) ⁻¹ᵁ V
  have hU : (U : Set (affLine k)).Nonempty := by
    refine ⟨(⟨RingHom.ker (Polynomial.evalRingHom c), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (Polynomial k)), ?_⟩
    show (sigma k) _ ∈ V
    have : (sigma k) (⟨RingHom.ker (Polynomial.evalRingHom c), RingHom.ker_isPrime _⟩ :
        PrimeSpectrum (Polynomial k)) = Pencil.baseClosedPoint k (1, c) := by
      refine PrimeSpectrum.ext ?_
      show Ideal.comap _ (RingHom.ker _) = RingHom.ker _
      rw [RingHom.comap_ker]
      congr 1
      refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
      fin_cases i <;> simp
    exact (this ▸ (hV (1, c)).2 hgood)
  obtain ⟨hd, -⟩ : ∃ _ : IsDomain ↥(etaleLocalRing (lineSite k) (affLine k) (lineSite_contains k)
      (zeroPoint k)), IsDiscreteValuationRing ↥(etaleLocalRing (lineSite k) (affLine k)
        (lineSite_contains k) (zeroPoint k)) := by
    obtain ⟨h1, h2, h3⟩ := stalk_zeroPoint_dvr k
    haveI := h1
    haveI := h2
    haveI := h3
    exact isDomain_and_isDiscreteValuationRing_etaleLocalRing (lineSite k) (affLine k)
      (lineSite_contains k) (zeroPoint k)
  have hbot := strictHenselizationToBase_bot_mem (lineSite k) (affLine k) (lineSite_contains k)
    (zeroPoint k) ((sigma k) ⁻¹ᵁ V) hU
  have hη : baseη k p = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _) := by
    refine (baseη_isGenericPoint k p).eq ?_
    show closure {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)} = Set.univ
    rw [PrimeSpectrum.closure_singleton]
    simp
  rw [hη]
  exact hbot

variable {k}

/-- The geometric generic point `η̄` of `S`, viewed as a geometric point of the open `V ∋ σ(η̄)`. -/
noncomputable def genericPointV (V : (Pencil.pencilBase k).Opens)
    (hV : ∀ p : baseT k, baseToPencilBase k (baseη k p) ∈ V) : GeometricPoint (V : Scheme.{u}) where
  residueField := (genericGeometricPoint k).residueField
  hom := IsOpenImmersion.lift V.ι (baseη k ≫ baseToPencilBase k) (by
    rintro _ ⟨p, rfl⟩; rw [Scheme.Opens.range_ι]; exact hV p)

/-- **(Sorried, d6-b.)** Pullback pasting: the generic fibre `X ×_S T` of `famF` is the geometric fibre of
`π ∣_ V` at `η̄ : T ⟶ V`, compatibly with the maps to `ℙ^t_{𝔸²}`.  (Both are the pullback of
`π : ℙ^t_{𝔸²} ⟶ 𝔸²` along `T ⟶ S ⟶ 𝔸²`, via pullback pasting and `π ⁻¹ᵁ V ⟶ ℙ^t` being an open
immersion over `V`.)  The iso is compatible with the projections to `Xbar`. -/
theorem exists_iso_genericFibre_geometricFibre (αs : Multiset k) (f : Polynomial k) (t : ℕ)
    (V : (Pencil.pencilBase k).Opens)
    (hV : ∀ p : baseT k, baseToPencilBase k (baseη k p) ∈ V) :
    ∃ e : VanishingCycles.genericFibre (famF k αs f t) (baseη k) ≅
        geometricFibre ((pencilC k αs f t).π ∣_ V) (genericPointV V hV),
      e.hom ≫ geometricFibreToSource ((pencilC k αs f t).π ∣_ V) (genericPointV V hV) ≫
          ((pencilC k αs f t).π ⁻¹ᵁ V).ι =
        VanishingCycles.genericFibreToSource (famF k αs f t) (baseη k) ≫
          pullback.fst (pencilC k αs f t).π (baseToPencilBase k) := by
  have hs : (genericPointV V hV).hom ≫ V.ι = baseη k ≫ baseToPencilBase k :=
    IsOpenImmersion.lift_fac V.ι (baseη k ≫ baseToPencilBase k) _
  -- `X_η̄` as a pullback of `π` along `η̄ ≫ σ`
  have h1 : IsPullback (pullback.fst (famF k αs f t) (baseη k) ≫
        pullback.fst (pencilC k αs f t).π (baseToPencilBase k))
      (pullback.snd (famF k αs f t) (baseη k)) (pencilC k αs f t).π
      (baseη k ≫ baseToPencilBase k) :=
    (IsPullback.of_hasPullback (famF k αs f t) (baseη k)).paste_horiz
      (IsPullback.of_hasPullback (pencilC k αs f t).π (baseToPencilBase k))
  -- the geometric fibre of `π ∣_ V` as a pullback of `π` along `η̄ ≫ σ`
  have h2 : IsPullback (pullback.fst ((pencilC k αs f t).π ∣_ V) (genericPointV V hV).hom ≫
        ((pencilC k αs f t).π ⁻¹ᵁ V).ι)
      (pullback.snd ((pencilC k αs f t).π ∣_ V) (genericPointV V hV).hom) (pencilC k αs f t).π
      (baseη k ≫ baseToPencilBase k) := by
    have h := (IsPullback.of_hasPullback ((pencilC k αs f t).π ∣_ V) (genericPointV V hV).hom).paste_horiz
      (isPullback_morphismRestrict (pencilC k αs f t).π V).flip
    convert h using 2
    exact hs.symm
  exact ⟨h1.isoIsPullback _ _ h2, by simpa using h1.isoIsPullback_hom_fst _ _ h2⟩

/-- **(Sorried, d6-c.)** The `j_!L` version of `Pencil.pencil_fibre_cohomology_iso` (SS21 Lemma 2.5): for
`K₀ = j_! L` (`L = coker(Λ ⟶ cover_* Λ)`), any two geometric points of a good open `V` have isomorphic
`RΓ` of the geometric fibres of `ℙ^t_V ⟶ V`.
Proof: either repeat the proof of `Pencil.pencil_fibre_cohomology_iso` with `pencil_isUniversallyLocallyAcyclicRelative`
replaced by the same statement for `j_! L` (ULA passes to the direct summand `j_! L` of `j_!(cover_* Λ)`,
`ℓ` odd — here `ℓ ≠ 2` follows from `ℓ` invertible and ... or from `hk`), or derive from the `cover_* Λ` version
by splitting `j_!cover_*Λ = j_!Λ ⊕ j_!L` and using that the `Λ`-summand has the same fibre cohomology. -/
theorem fibre_cohomology_iso_famK₀ (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) (hℓK : IsUnit (ℓ : k))
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) (t : ℕ)
    (V : (Pencil.pencilBase k).Opens) (hV : Pencil.IsGoodOpen k f (gOf k αs) t V)
    (s₁ s₂ : GeometricPoint (V : Scheme.{u})) :
    Nonempty ((smallEtaleDerivedGlobalSections (geometricFibre ((pencilC k αs f t).π ∣_ V) s₁)).obj
        ((smallEtaleDerivedPullbackAb (geometricFibreToSource ((pencilC k αs f t).π ∣_ V) s₁)).obj
          ((smallEtaleDerivedPullbackAb ((pencilC k αs f t).π ⁻¹ᵁ V).ι).obj (famK₀ k αs f t ℓ))) ≅
      (smallEtaleDerivedGlobalSections (geometricFibre ((pencilC k αs f t).π ∣_ V) s₂)).obj
        ((smallEtaleDerivedPullbackAb (geometricFibreToSource ((pencilC k αs f t).π ∣_ V) s₂)).obj
          ((smallEtaleDerivedPullbackAb ((pencilC k αs f t).π ⁻¹ᵁ V).ι).obj (famK₀ k αs f t ℓ)))) := by
  have hgm : (gOf k αs).Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ (fun α _ => Polynomial.monic_X_sub_C α)
  refine Pencil.pencil_fibre_cohomology_iso k f (gOf k αs) t hgm (Ring.two_ne_zero hk) ℓ hℓ2 hℓK
    (pencilC k αs f t) (famK₀ k αs f t ℓ)
    (Pencil.isExtensionByZero_derivedExtensionByZeroAb _ _) V hV
    (Pencil.isGE_mapDerivedCategory_obj _ _ 0 inferInstance) ?_ s₁ s₂
  exact torsionCohomologyProperty_extensionByZero_mapDerivedCategory.{u, 0} _ _
    (Pencil.torsionCohomologyProperty_kummerSheafComplex _ ℓ)

/-- The geometric point `(0, 1)` of the good open `V` (the monic point). -/
noncomputable def monicPointV (αs : Multiset k) (f : Polynomial k) (t : ℕ) (V : (Pencil.pencilBase k).Opens)
    (hV : Pencil.IsGoodOpen k f (gOf k αs) t V) : GeometricPoint (V : Scheme.{u}) where
  residueField := k
  hom := IsOpenImmersion.lift V.ι
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (![0, 1] : Fin 2 → k)))) (by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hp : (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (![0, 1] : Fin 2 → k)))) p =
        Pencil.baseClosedPoint k (0, 1) := by
      refine PrimeSpectrum.ext ?_
      have hb : p.asIdeal = ⊥ := (Ideal.eq_bot_or_top _).resolve_right p.2.ne_top
      show Ideal.comap _ p.asIdeal = RingHom.ker _
      rw [hb, RingHom.ker_eq_comap_bot]
      rfl
    exact hp ▸ (hV (0, 1)).2 (Pencil.zero_one_mem_goodLocus f (gOf k αs) t))

section MonicChart

/-- Evaluation of the base ring `k[c₁, c₂]` of the pencil at the point `(0, 1)`. -/
noncomputable def monicEv (k : Type u) [Field k] : MvPolynomial (Fin 2) k →+* k :=
  (MvPolynomial.aeval (R := k) (S₁ := k) ![0, 1]).toRingHom

/-- `monicEv` restricts to the identity on constants. -/
theorem monicEv_C (r : k) : monicEv k (MvPolynomial.C r) = r := by
  simp [monicEv]

/-- Specializing the monic parameters via `monicEv` maps the pencil norm polynomial to the explicit polynomial of the generic fibre. -/
theorem map_monicEv_pencilNorm {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) (t : ℕ) :
    MvPolynomial.map (monicEv k) (Pencil.pencilNorm k f (gOf k αs) t) =
      fibrePoly (rootsNorm αs t) 1 := by
  classical
  have hg : (gOf k αs).Monic := Polynomial.monic_multiset_prod_of_monic _ _
    fun _ _ => Polynomial.monic_X_sub_C _
  have hroots : (gOf k αs).roots = αs := Polynomial.roots_multiset_prod_X_sub_C αs
  have hsep : Squarefree (gOf k αs) := rootPoly_squarefree hnd
  have hspl : (gOf k αs).Splits := rootPoly_splits αs
  unfold Pencil.pencilNorm
  rw [ChowlaAndTwinPrimeOverFqT.map_intervalNormPoly (hg.map _)]
  have e1 : ((gOf k αs).map (algebraMap k (Pencil.BaseRing k))).map (monicEv k) = gOf k αs := by
    rw [Polynomial.map_map]
    convert Polynomial.map_id using 2
    exact RingHom.ext fun r => monicEv_C r
  have e2 : (Pencil.pencilBaseElt k f t).map (monicEv k) = Polynomial.X ^ t := by
    have hc : (monicEv k).comp (algebraMap k (Pencil.BaseRing k)) = RingHom.id k :=
      RingHom.ext fun r => monicEv_C r
    have h0 : monicEv k (MvPolynomial.X 0) = 0 := by simp [monicEv]
    have h1 : monicEv k (MvPolynomial.X 1) = 1 := by simp [monicEv]
    simp only [Pencil.pencilBaseElt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_map, hc, h0, h1]
    simp
  rw [e1, e2, ChowlaAndTwinPrimeOverFqT.intervalNormPoly_eq_prod hg hsep hspl]
  unfold rootsNorm fibrePoly
  rw [map_multiset_prod, Multiset.map_map, Finset.prod, Multiset.toFinset_val, hroots]
  rw [Multiset.dedup_eq_self.2 hnd]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp [linForm, Fin.sum_univ_castSucc, add_comm]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Base change of `k[c][h]` along `(0,1)` is `k[h]`. -/
theorem isPushout_monicEv_fibre (t : ℕ) :
    IsPushout (CommRingCat.ofHom (monicEv k))
      (CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.FibreRing k t)))
      (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin t) k)))
      (CommRingCat.ofHom (MvPolynomial.map (monicEv k))) := by
  letI : Algebra (Pencil.BaseRing k) k := (monicEv k).toAlgebra
  exact CommRingCat.isPushout_iff_isPushout.mpr
    (inferInstance : Algebra.IsPushout (Pencil.BaseRing k) k (Pencil.FibreRing k t)
      (MvPolynomial (Fin t) k))

/-- The ring map `k[c][h][1/N] → k[h][1/G₁]` induced by specialisation at `(0,1)`. -/
noncomputable def monicAway {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) (t : ℕ) :
    Pencil.AffineRing k f (gOf k αs) t →+*
      PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 1) :=
  IsLocalization.Away.lift (Pencil.pencilNorm k f (gOf k αs) t)
    (g := (algebraMap (MvPolynomial (Fin t) k)
      (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 1))).comp
        (MvPolynomial.map (monicEv k)))
    (by
      rw [RingHom.comp_apply, map_monicEv_pencilNorm hnd f t]
      exact IsLocalization.Away.algebraMap_isUnit _)

/-- `U_{G₁}` is the fibre of `𝒰 → 𝔸²` over the point `(0, 1)`. -/
theorem isPullback_monicAway {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) (t : ℕ) :
    IsPullback (Kummer.toSpec (fibrePoly (rootsNorm αs t) 1))
      (Spec.map (CommRingCat.ofHom (monicAway hnd f t)))
      (Spec.map (CommRingCat.ofHom (monicEv k)))
      (Pencil.pencilProj k f (gOf k αs) t) := by
  have hN := map_monicEv_pencilNorm hnd f t
  have h2 : IsPushout (CommRingCat.ofHom (MvPolynomial.map (monicEv k)))
      (CommRingCat.ofHom (algebraMap (Pencil.FibreRing k t) (Pencil.AffineRing k f (gOf k αs) t)))
      (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin t) k)
        (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 1))))
      (CommRingCat.ofHom (monicAway hnd f t)) := by
    haveI : IsLocalization ((Submonoid.powers (Pencil.pencilNorm k f (gOf k αs) t)).map
        (MvPolynomial.map (monicEv k)))
        (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 1)) := by
      rw [Submonoid.map_powers, hN]
      infer_instance
    exact CommRingCat.isPushout_of_isLocalization (MvPolynomial.map (monicEv k)) (monicAway hnd f t)
      (RingHom.ext fun x => IsLocalization.lift_eq _ x) (Submonoid.powers (Pencil.pencilNorm k f (gOf k αs) t))
  have h3 := (isPushout_monicEv_fibre (k := k) t).flip.paste_horiz h2.flip
  have h4 := (isPullback_SpecMap_of_isPushout _ _ _ _ h3).flip
  have e1 : CommRingCat.ofHom (algebraMap k (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 1))) =
      CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin t) k)) ≫
        CommRingCat.ofHom (algebraMap (MvPolynomial (Fin t) k)
          (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 1))) :=
    CommRingCat.hom_ext (RingHom.ext fun x => IsScalarTower.algebraMap_apply k
      (MvPolynomial (Fin t) k) (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 1)) x)
  have e2 : CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.AffineRing k f (gOf k αs) t)) =
      CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.FibreRing k t)) ≫
        CommRingCat.ofHom (algebraMap (Pencil.FibreRing k t) (Pencil.AffineRing k f (gOf k αs) t)) :=
    CommRingCat.hom_ext (RingHom.ext fun x => IsScalarTower.algebraMap_apply (Pencil.BaseRing k)
      (Pencil.FibreRing k t) (Pencil.AffineRing k f (gOf k αs) t) x)
  rw [Kummer.toSpec, specStructureMap, e1, Pencil.pencilProj, e2]
  exact h4

end MonicChart

/-- **(d6-d(a).)** The chart of the monic fibre: the base change of the open chart
`𝒰 = pencilAffine ⊂ ℙ^t_{𝔸²}` along `Z' ⟶ π⁻¹V ⟶ ℙ^t_{𝔸²}` (`Z'` the fibre of `π ∣_ V` over the monic point
`(0, 1)`) is `U_{G₁} = Spec k[x][1/G₁]`, `G₁ = fibrePoly (rootsNorm αs t) 1`: there are an open immersion
`j' : U_{G₁} ⟶ Z'`, compatible with the structure maps to `Spec k`, and `φ : U_{G₁} ⟶ 𝒰` making the square
a pullback.  Same proof as `exists_specialFibre_chart` (d5-a) with the point `(1, 0)` replaced by `(0, 1)`
(`f` drops out: the pencil element at `(0, 1)` is `h` itself, the norm is `∏_α (h(α))`-type
`rootsNorm`; `Pencil.pencilNorm` specialised at `(0, 1)`). -/
theorem exists_monicFibre_chart (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (V : (Pencil.pencilBase k).Opens) (hV : Pencil.IsGoodOpen k f (gOf k αs) t V) :
    ∃ (j' : Kummer.U k (fibrePoly (rootsNorm αs t) 1) ⟶
          geometricFibre ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV))
      (ψ : Pencil.AffineRing k f (gOf k αs) t →+*
        PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 1))
      (_ : IsOpenImmersion j'),
      ψ (algebraMap _ _ (Pencil.pencilNorm k f (gOf k αs) t)) =
          algebraMap _ _ (fibrePoly (rootsNorm αs t) 1) ∧
      j' ≫ pullback.snd ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV).hom =
          Kummer.toSpec (fibrePoly (rootsNorm αs t) 1) ∧
        IsPullback j' (Spec.map (CommRingCat.ofHom ψ)) (geometricFibreToSource ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV) ≫
            ((pencilC k αs f t).π ⁻¹ᵁ V).ι) (pencilC k αs f t).j := by
  set G₁ := fibrePoly (rootsNorm αs t) 1 with hG₁
  set C := pencilC k αs f t with hC
  set m := monicPointV (k := k) αs f t V hV with hm
  set φ₀ : Kummer.U k G₁ ⟶ Pencil.pencilAffine k f (gOf k αs) t :=
    Spec.map (CommRingCat.ofHom (monicAway hnd f t)) with hφ₀
  have hs : m.hom ≫ V.ι = Spec.map (CommRingCat.ofHom (MvPolynomial.eval (![0, 1] : Fin 2 → k))) :=
    IsOpenImmersion.lift_fac _ _ _
  have hsq : IsPullback (Kummer.toSpec G₁) φ₀ (m.hom ≫ V.ι)
      (Pencil.pencilProj k f (gOf k αs) t) := by
    have h := isPullback_monicAway hnd f t
    have hev : (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (![0, 1] : Fin 2 → k))) :
        _ ⟶ Pencil.pencilBase k) = Spec.map (CommRingCat.ofHom (monicEv k)) := by
      congr 2
    have hs' : m.hom ≫ V.ι = Spec.map (CommRingCat.ofHom (monicEv k)) := hs.trans hev
    exact hs'.symm ▸ h
  have hp : IsPullback (pullback.snd (C.π ∣_ V) m.hom)
      (pullback.fst (C.π ∣_ V) m.hom ≫ (C.π ⁻¹ᵁ V).ι) (m.hom ≫ V.ι) C.π := by
    have h := (IsPullback.of_hasPullback (C.π ∣_ V) m.hom).paste_horiz
      (isPullback_morphismRestrict C.π V).flip
    exact h.flip
  have hw : Kummer.toSpec G₁ ≫ m.hom ≫ V.ι = (φ₀ ≫ C.j) ≫ C.π := by
    rw [Category.assoc, C.comm, ← hsq.w]
  let j' : Kummer.U k G₁ ⟶ geometricFibre (C.π ∣_ V) m :=
    hp.lift (Kummer.toSpec G₁) (φ₀ ≫ C.j) hw
  have hj'snd : j' ≫ pullback.snd (C.π ∣_ V) m.hom = Kummer.toSpec G₁ := hp.lift_fst _ _ _
  have hj'q : j' ≫ pullback.fst (C.π ∣_ V) m.hom ≫ (C.π ⁻¹ᵁ V).ι = φ₀ ≫ C.j := hp.lift_snd _ _ _
  have hpb : IsPullback j' φ₀ (pullback.fst (C.π ∣_ V) m.hom ≫ (C.π ⁻¹ᵁ V).ι) C.j := by
    refine IsPullback.of_right (h₁₂ := pullback.snd (C.π ∣_ V) m.hom)
      (h₂₂ := C.π) ?_ hj'q hp
    rw [hj'snd, C.comm]
    exact hsq
  haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback hpb.flip inferInstance
  have hψ : monicAway hnd f t (algebraMap _ _ (Pencil.pencilNorm k f (gOf k αs) t)) =
      algebraMap _ _ G₁ := by
    rw [monicAway, IsLocalization.Away.lift, IsLocalization.lift_eq, RingHom.comp_apply,
      map_monicEv_pencilNorm hnd f t]
  exact ⟨j', monicAway hnd f t, inferInstance, hψ, hj'snd, hpb⟩

/-- **(Sorried, d6-d(c).)** Compatibility of the Kummer sheaf with the ring map along `φ` of
`exists_monicFibre_chart`: the inverse image of `famL` is the Kummer sheaf of `G₁`.  Same as
`nonempty_derivedPullback_famL_iso` (d5-c) with `(0, 1)` in place of `(1, 0)`. -/
theorem nonempty_derivedPullback_famL_iso_monic (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (V : (Pencil.pencilBase k).Opens) (hV : Pencil.IsGoodOpen k f (gOf k αs) t V)
    (ψ : Pencil.AffineRing k f (gOf k αs) t →+*
      PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 1))
    (hψ : ψ (algebraMap _ _ (Pencil.pencilNorm k f (gOf k αs) t)) =
      algebraMap _ _ (fibrePoly (rootsNorm αs t) 1)) :
    Nonempty ((smallEtaleDerivedPullbackAb (Spec.map (CommRingCat.ofHom ψ))).obj
        (famL k αs f t ℓ) ≅
      kummerComplex ℓ (fibrePoly (rootsNorm αs t) 1) hk) := by
  obtain ⟨e⟩ := ChowlaAndTwinPrimeOverFqT.nonempty_inverseImage_kummerSheafN_iso ℓ ψ _ _ hψ
  let e₁ := (etaleModuleForgetPullbackAbIso.{u} (ZMod ℓ) (Spec.map (CommRingCat.ofHom ψ))).app
    (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ (algebraMap (Pencil.FibreRing k t)
      (Pencil.AffineRing k f (gOf k αs) t) (Pencil.pencilNorm k f (gOf k αs) t)))
  let e₂ := (etaleModuleForgetAb (ZMod ℓ) (Kummer.U k (fibrePoly (rootsNorm αs t) 1))).mapIso e
  exact ⟨((smallEtalePullbackAb (Spec.map (CommRingCat.ofHom ψ))).mapDerivedCategorySingleFunctor
      0).app _ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso (e₁ ≪≫ e₂)⟩

/-- The cohomology of the fibre of `ℙ^t_V ⟶ V` over the monic point `(0, 1)` with
coefficients in `j_! L` is `Kummer.Hc` of `fibrePoly (rootsNorm αs t) 1`: the fibre is `ℙ^t_k`, the restriction of
`K₀` is `j'_! L_{G₁}` (chart `exists_monicFibre_chart`, `nonempty_derivedPullback_extensionByZero_iso`,
`nonempty_derivedPullback_famL_iso_monic`), then compactification independence
(`nonempty_cohomologyGroup_extensionByZero_equiv_Hc`). -/
theorem monicFibre_cohomology (hk : ringChar k ≠ 2) (hℓK : IsUnit (ℓ : k))
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (V : (Pencil.pencilBase k).Opens) (hV : Pencil.IsGoodOpen k f (gOf k αs) t V) (i : ℤ) :
    Nonempty (VanishingCycles.cohomologyGroup (geometricFibre ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV))
        ((smallEtaleDerivedPullbackAb (geometricFibreToSource ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV))).obj
          ((smallEtaleDerivedPullbackAb ((pencilC k αs f t).π ⁻¹ᵁ V).ι).obj (famK₀ k αs f t ℓ))) i ≃+
      Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i) := by
  obtain ⟨j', ψ, hj, hψ, hp, hpb⟩ := exists_monicFibre_chart (k := k) hk hnd f V hV
  obtain ⟨e₁⟩ := nonempty_derivedPullback_extensionByZero_iso (pencilC k αs f t).j
    (geometricFibreToSource ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV) ≫
      ((pencilC k αs f t).π ⁻¹ᵁ V).ι) j' (Spec.map (CommRingCat.ofHom ψ)) hpb
  obtain ⟨e₂⟩ := nonempty_derivedPullback_famL_iso_monic (ℓ := ℓ) hk hnd f V hV ψ hψ
  haveI : IsProper ((pencilC k αs f t).π ∣_ V) := inferInstance
  have hpr : IsProper (pullback.snd ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV).hom) :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback _ _) inferInstance
  haveI : @IsProper (geometricFibre ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV))
      (Spec (CommRingCat.of k))
      (pullback.snd ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV).hom) := hpr
  obtain ⟨e₃⟩ := nonempty_cohomologyGroup_extensionByZero_equiv_Hc (ℓ := ℓ)
    (fibrePoly (rootsNorm αs t) 1) hk
    (pullback.snd ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV).hom) j' hp i
  obtain ⟨c⟩ := nonempty_cohomologyGroup_pullback_comp
    (geometricFibreToSource ((pencilC k αs f t).π ∣_ V) (monicPointV αs f t V hV))
    ((pencilC k αs f t).π ⁻¹ᵁ V).ι (famK₀ k αs f t ℓ) i
  have e₄ : (smallEtaleDerivedPullbackAb (geometricFibreToSource ((pencilC k αs f t).π ∣_ V)
      (monicPointV αs f t V hV) ≫ ((pencilC k αs f t).π ⁻¹ᵁ V).ι)).obj (famK₀ k αs f t ℓ) ≅
      (Pencil.derivedExtensionByZeroAb j').obj
        (kummerComplex ℓ (fibrePoly (rootsNorm αs t) 1) hk) :=
    e₁.app (famL k αs f t ℓ) ≪≫ (Pencil.derivedExtensionByZeroAb j').mapIso e₂
  exact ⟨c.symm.trans ((((DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
    ((smallEtaleDerivedGlobalSections _).mapIso e₄)).addCommGroupIsoToAddEquiv).trans e₃)⟩

/-- **d6. Cohomology of the geometric generic fibre.** -/
theorem genericFibre_cohomology (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) (hℓK : IsUnit (ℓ : k))
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ} (htd : t ≤ Multiset.card αs)
    (i : ℤ) :
    Nonempty (VanishingCycles.cohomologyGroup (VanishingCycles.genericFibre (famF k αs f t) (baseη k))
        ((smallEtaleDerivedPullbackAb
          (VanishingCycles.genericFibreToSource (famF k αs f t) (baseη k))).obj (famK k αs f t ℓ)) i ≃+
      Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i) := by
  classical
  obtain ⟨V, hV, hη⟩ := exists_goodOpen_baseη k αs hnd f t
  obtain ⟨e, he⟩ := exists_iso_genericFibre_geometricFibre αs f t V hη
  -- the sheaf on the generic fibre is the pullback of `K₀` along `e ≫ fibre → Xbar`
  have h1 : VanishingCycles.genericFibreToSource (famF k αs f t) (baseη k) ≫
      pullback.fst (pencilC k αs f t).π (baseToPencilBase k) =
      e.hom ≫ (geometricFibreToSource ((pencilC k αs f t).π ∣_ V) (genericPointV V hη) ≫
          ((pencilC k αs f t).π ⁻¹ᵁ V).ι) := by rw [← he]
  obtain ⟨c1⟩ := nonempty_cohomologyGroup_pullback_comp
    (VanishingCycles.genericFibreToSource (famF k αs f t) (baseη k))
    (pullback.fst (pencilC k αs f t).π (baseToPencilBase k)) (famK₀ k αs f t ℓ) i
  rw [h1] at c1
  obtain ⟨c2⟩ := nonempty_cohomologyGroup_pullback_comp e.hom
    (geometricFibreToSource ((pencilC k αs f t).π ∣_ V) (genericPointV V hη) ≫
          ((pencilC k αs f t).π ⁻¹ᵁ V).ι) (famK₀ k αs f t ℓ) i
  obtain ⟨c3⟩ := nonempty_cohomologyGroup_pullback_iso e
    ((smallEtaleDerivedPullbackAb (geometricFibreToSource ((pencilC k αs f t).π ∣_ V)
      (genericPointV V hη) ≫ ((pencilC k αs f t).π ⁻¹ᵁ V).ι)).obj (famK₀ k αs f t ℓ)) i
  obtain ⟨c4⟩ := nonempty_cohomologyGroup_pullback_comp
    (geometricFibreToSource ((pencilC k αs f t).π ∣_ V) (genericPointV V hη))
    ((pencilC k αs f t).π ⁻¹ᵁ V).ι (famK₀ k αs f t ℓ) i
  obtain ⟨c5⟩ := nonempty_cohomologyGroup_of_iso
    (fibre_cohomology_iso_famK₀ hℓ2 hk hℓK hnd f t V hV (genericPointV V hη) (monicPointV αs f t V hV)).some i
  obtain ⟨c6⟩ := monicFibre_cohomology hk hℓK hnd f V hV i
  exact ⟨c1.symm.trans (c2.trans (c3.trans (c4.trans (c5.trans c6))))⟩

end PencilData
end LocalModel
end ChowlaDraft
