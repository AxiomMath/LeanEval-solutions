module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnbounded
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ExtensionTorsor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationExists
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LocallyConstantDevissage
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeProjection
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCoverDescent
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticExtend
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Pic
public import LeanEval.Chowla.ChowlaDraft.Etale.FiniteEtaleSplit
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.LocalAtTarget
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.FieldTarget
public import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.FiniteDegree
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UniversallyBoundedFinite
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.KummerCore
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.KummerDiagonal

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Kummer sheaves on arrangements: cover theory and the algebraic/non-extension parts
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r)

open Arrangement

/-- The Kummer double cover `y² = g` of `U` (`U` is affine), for a unit `g` of `Γ(U, ⊤)`:
the scheme `Spec Γ(U)[y]/(y² - g)` mapping to `U ≅ Spec Γ(U)`. -/
noncomputable def kummerCoverHom (g : Γ(A.U, ⊤)ˣ) :
    Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))) ⟶ A.U :=
  ChowlaDraft.QuadraticCover.coverHom (g : Γ(A.U, ⊤)) ≫ A.U.isoSpec.inv

lemma ΓSpecIso_kummerCoverHom_appTop (g : Γ(A.U, ⊤)ˣ) (x : Γ(A.U, ⊤)) :
    (Scheme.ΓSpecIso (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))).hom
        ((A.kummerCoverHom g).appTop x) =
      algebraMap Γ(A.U, ⊤) (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))) x := by
  unfold kummerCoverHom
  rw [Scheme.Hom.comp_appTop]
  have h0 : A.U.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(A.U, ⊤)).hom := Scheme.toSpecΓ_appTop _
  have h1 : (A.U.isoSpec.inv.appTop) = (Scheme.ΓSpecIso Γ(A.U, ⊤)).inv := by
    have := A.U.isoSpec.inv_hom_id
    have h3 := congrArg Scheme.Hom.appTop this
    rw [Scheme.Hom.comp_appTop, h0] at h3
    refine (cancel_epi (Scheme.ΓSpecIso Γ(A.U, ⊤)).hom).1 (h3.trans ?_)
    simp
  rw [h1]
  have := congr($(Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (algebraMap Γ(A.U, ⊤) (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))))).hom
    ((Scheme.ΓSpecIso Γ(A.U, ⊤)).inv x))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [QuadraticCover.coverHom]
  erw [this]
  simp only [CommRingCat.hom_ofHom]
  congr 1
  exact (Scheme.ΓSpecIso Γ(A.U, ⊤)).inv_hom_id_apply x

/-- `g` has odd valuation along `H_i`: it is not a unit-times-square near the generic point of
`H_i`, i.e. there are no `s ∈ Γ(U)` and unit `h` of `U_i'` with `g = s² · h|_U`. -/
def OddAlong (g : Γ(A.U, ⊤)ˣ) (i : Fin (r + 1)) : Prop :=
  ¬ ∃ (s : Γ(A.U, ⊤)) (h : Γ((A.opensWithout i).toScheme, ⊤)ˣ),
    (g : Γ(A.U, ⊤)) = s ^ 2 * (A.incl i).appTop (h : Γ((A.opensWithout i).toScheme, ⊤))

/-- `L` is a quadratic Kummer sheaf of `Λ = ℤ/ℓ`-modules on `U` (char `≠ 2`): there is a unit `g`
of `Γ(U)` such that `L` is the `(-1)`-part of the pushforward of the constant sheaf along the
degree-2 finite étale cover `y² = g` (so `L` is lisse of rank one and order two, tame with local
monodromy `-1` along the `H_i` where `g` has odd valuation), and for each `i` it does not extend to
a lisse sheaf on `U_i'`. -/
structure IsKummerSheaf (ℓ : ℕ) (L : EtaleModules.{u, 0} (ZMod ℓ) A.U) : Prop where
  lisse : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} A.U.smallEtaleTopology (ZMod ℓ) L
  cover : ∃ (g : Γ(A.U, ⊤)ˣ) (_ : IsUnit (2 : Γ(A.U, ⊤))),
    Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L)
  ramified : ∀ i, ¬ ∃ M : EtaleModules.{u, 0} (ZMod ℓ) (A.opensWithout i).toScheme,
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} (A.opensWithout i).toScheme.smallEtaleTopology
        (ZMod ℓ) M ∧
      Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) (A.incl i)).obj M ≅ L)

/-- **Lisse part.** A direct summand `L` of `π_*Λ` for the finite étale double cover `π : y² = g`
(`2` invertible) is a finite-type locally constant sheaf. -/
theorem isFiniteTypeLocallyConstant_of_cover (ℓ : ℕ) [Fact ℓ.Prime] (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L)) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} A.U.smallEtaleTopology (ZMod ℓ) L := by
  obtain ⟨e⟩ := hL
  have hunit : ∀ S : Scheme.{u}, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      S.smallEtaleTopology (ZMod ℓ) (ExtensionTorsor.unitSheaf (X := S) ℓ) := fun S =>
    Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_of_constant.{u, u + 1, 0, 0}
      S.smallEtaleTopology (ZMod ℓ)
      (E := ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))
      ((ModuleCat.isFG_iff _).2 (Module.Finite.equiv (ULift.moduleEquiv (R := ZMod ℓ)).symm))
      (Iso.refl _)
  have : IsFinite (A.kummerCoverHom g) := by
    unfold kummerCoverHom
    have := ChowlaDraft.QuadraticCover.isFinite_coverHom (G := (g : Γ(A.U, ⊤)))
    infer_instance
  have : Etale (A.kummerCoverHom g) := by
    unfold kummerCoverHom
    have := ChowlaDraft.QuadraticCover.etale_coverHom h2 g.isUnit
    infer_instance
  have hP : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1, u, u + 1, 0} (ZMod ℓ)
      A.U.smallEtaleTopology
      ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
          (g : Γ(A.U, ⊤))))) ℓ)) :=
    Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_finiteEtalePushforward_modules.{u, 0, 0}
      (A.kummerCoverHom g) (ZMod ℓ) _ (hunit _)
  have hB : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      A.U.smallEtaleTopology (ZMod ℓ) (ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L) :=
    ObjectProperty.prop_of_iso _ e hP
  have hc := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{u, u + 1, 0, 0}
    A.U.smallEtaleTopology (ZMod ℓ) (Limits.biprod.inl : ExtensionTorsor.unitSheaf (X := A.U) ℓ ⟶ _)
    (hunit _) hB
  exact ObjectProperty.prop_of_iso _
    (Limits.IsColimit.coconePointUniqueUpToIso (Limits.cokernelIsCokernel _)
      (Limits.biprod.isCokernelInlCokernelFork _ _)) hc

/-- **Purity step (cover theory).**  Let `V` be a normal integral locally noetherian scheme,
`j : U ⟶ V` a dense open immersion and `Y ⟶ U` the Kummer cover `y² = g`.  If the Kummer cover
splits (has a section) after pull-back to `B ×_V U`, for some irreducible finite étale surjective
`b : B ⟶ V`, then it extends to a finite étale cover `W ⟶ V`.
(Sketch: `π₁(U) → π₁(V)` is surjective (`surjective_galoisToFundamentalGroup`); the Galois closure
of `B` makes the kernel of `π₁(U) → π₁(V)` act trivially on the fibre of `Y`; hence the `π₁(U)`-set
`Y_x` comes from a finite `π₁(V)`-set, i.e. from a finite étale `W ⟶ V`, and `W ×_V U ≅ Y` by the
Galois-category equivalence over `U`.) -/
theorem exists_extended_cover_of_split_pullback (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (V : Scheme.{u}) [IsIntegral V] [IsNormal V] [IsLocallyNoetherian V]
    (j : A.U ⟶ V) [IsOpenImmersion j] (hj : DenseRange j)
    (B : Scheme.{u}) [IrreducibleSpace B] (b : B ⟶ V) [IsFinite b] [Etale b] [Surjective b]
    (t : Limits.pullback b j ⟶ Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))))
    (ht : t ≫ A.kummerCoverHom g = Limits.pullback.snd b j) :
    ∃ (W : Scheme.{u}) (p : W ⟶ V)
      (q : Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))) ⟶ W),
      IsFinite p ∧ Etale p ∧ IsPullback q (A.kummerCoverHom g) p j := by
  let j' : Spec Γ(A.U, ⊤) ⟶ V := A.U.isoSpec.inv ≫ j
  have hj' : DenseRange j' := hj.comp A.U.isoSpec.inv.surjective.denseRange j.continuous
  let m : Limits.pullback b j' ⟶ Limits.pullback b j :=
    Limits.pullback.map b j' b j (𝟙 B) A.U.isoSpec.inv (𝟙 V) (by simp) (by simp [j'])
  have ht' : (m ≫ t) ≫ ChowlaDraft.QuadraticCover.coverHom (g : Γ(A.U, ⊤)) =
      Limits.pullback.snd b j' := by
    have h1 : (m ≫ t) ≫ ChowlaDraft.QuadraticCover.coverHom (g : Γ(A.U, ⊤)) ≫ A.U.isoSpec.inv =
        Limits.pullback.snd b j' ≫ A.U.isoSpec.inv := by
      have := ht
      unfold kummerCoverHom at this
      simp only [Category.assoc] at this ⊢
      rw [this]
      simp [m]
    rw [← cancel_mono A.U.isoSpec.inv]
    simpa using h1
  obtain ⟨W, p, q, hp1, hp2, hq⟩ := exists_extended_cover_spec (g : Γ(A.U, ⊤)) h2 g.isUnit V j'
    hj' B b (m ≫ t) ht'
  refine ⟨W, p, q, hp1, hp2, ?_⟩
  exact hq.of_iso' (Iso.refl _) (Iso.refl _) A.U.isoSpec (Iso.refl _) (by simp)
    (by simp [kummerCoverHom]) (by simp) (by simp [j'])

/-- The Kummer double cover `y² = g` of `A.U` is finite locally free of rank `2`. -/
theorem isFiniteLocallyFreeOfRank_kummerCoverHom (g : Γ(A.U, ⊤)ˣ) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (A.kummerCoverHom g) 2 := by
  unfold kummerCoverHom
  haveI : Nonempty A.U := (A.nonempty_opensOf Finset.univ).to_subtype
  haveI : Nontrivial Γ(A.U, ⊤) := by
    have : Nonempty (PrimeSpectrum Γ(A.U, ⊤)) :=
      Nonempty.map (Scheme.isoSpec A.U).hom.homeomorph.toFun inferInstance
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 this
  have h : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (ChowlaDraft.QuadraticCover.coverHom (g : Γ(A.U, ⊤))) 2 := by
    refine (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module _ _ 2).2 ?_
    refine Module.IsFiniteLocallyFreeOfRank.of_basis ?_
    have hd : (ChowlaDraft.QuadraticCover.poly (g : Γ(A.U, ⊤))).natDegree = 2 := by
      unfold ChowlaDraft.QuadraticCover.poly
      exact Polynomial.natDegree_X_pow_sub_C
    exact (AdjoinRoot.powerBasis' (ChowlaDraft.QuadraticCover.monic_poly
      (g : Γ(A.U, ⊤)))).basis.reindex (finCongr (by
        rw [AdjoinRoot.powerBasis'_dim, hd]))
  exact Stacks.Morphisms.isFiniteLocallyFreeOfRank_postcomp A.U.isoSpec.symm _ h

/-- **Scheme-level splitting.** A degree-2 Kummer cover of a connected `U`-scheme `S` (`2` invertible)
whose total space is disconnected has a section.  (Locally on `S` this is
`ChowlaDraft.QuadraticCover.exists_sections_of_not_connected_aux`; the sections glue because the two
sections over an affine `S` are distinguished by the two clopen pieces.) -/
theorem exists_section_of_not_connectedSpace_pullback (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (S : Scheme.{u}) [ConnectedSpace S] (s : S ⟶ A.U)
    (hc : ¬ ConnectedSpace ↥(Limits.pullback s (A.kummerCoverHom g))) :
    ∃ t : S ⟶ Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))),
      t ≫ A.kummerCoverHom g = s := by
  have : IsFinite (A.kummerCoverHom g) := by
    unfold kummerCoverHom
    have := ChowlaDraft.QuadraticCover.isFinite_coverHom (G := (g : Γ(A.U, ⊤)))
    infer_instance
  have : Etale (A.kummerCoverHom g) := by
    unfold kummerCoverHom
    have := ChowlaDraft.QuadraticCover.etale_coverHom h2 g.isUnit
    infer_instance
  exact exists_section_of_not_connectedSpace_pullback_of_rank_two _
    (A.isFiniteLocallyFreeOfRank_kummerCoverHom g) s hc

/-- A connected Kummer double cover of a `U`-scheme étale over `U` (hence normal) is irreducible:
`S` is étale over the normal scheme `U`, so normal, so `Y = S ×_U Y₀` (étale over `S`) is normal,
and a connected normal locally noetherian scheme is irreducible. -/
theorem irreducibleSpace_pullback_kummerCover (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (S : Scheme.{u}) (s : S ⟶ A.U) [Etale s]
    [ConnectedSpace ↥(Limits.pullback s (A.kummerCoverHom g))] :
    IrreducibleSpace ↥(Limits.pullback s (A.kummerCoverHom g)) := by
  haveI : Etale (A.kummerCoverHom g) := by
    unfold kummerCoverHom
    have := ChowlaDraft.QuadraticCover.etale_coverHom h2 g.isUnit
    infer_instance
  haveI : IsNormal A.U := inferInstance
  haveI : IsLocallyNoetherian A.U := inferInstance
  haveI : IsNormal S := isNormal_of_etale s
  haveI : IsNormal (Limits.pullback s (A.kummerCoverHom g)) :=
    isNormal_of_etale (Limits.pullback.fst s (A.kummerCoverHom g))
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  haveI : IsLocallyNoetherian (Limits.pullback s (A.kummerCoverHom g)) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (Limits.pullback.fst s (A.kummerCoverHom g))
  haveI := isIntegral_of_isNormal_of_connectedSpace (Limits.pullback s (A.kummerCoverHom g))
  infer_instance

/-- **Two independent sections.**  Let `S` be an irreducible étale `U`-scheme whose Kummer double
cover `Y = S ×_U Y₀` is irreducible, and `T = Y` as an étale `U`-scheme.  Then `π_*Λ(T) =
Λ(Y ×_U Y₀)` contains two linearly independent elements, namely `1` and the indicator function of
the diagonal `Y ⊂ Y ×_S Y ≅ Y ×_U Y₀`, which is clopen (`Y ⟶ S` is étale and separated) with
nonempty complement (the graph of the deck involution, disjoint from the diagonal as `2` is
invertible: `Y ×_S Y ≅ Y ⊔ Y`, cf. `ChowlaDraft.QuadraticCover.nonempty_algEquiv_prod`). -/
theorem exists_linearIndependent_pair_pushforward_unit (ℓ : ℕ) [Fact ℓ.Prime] (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (S : Scheme.{u}) (s : S ⟶ A.U) [Etale s] [IrreducibleSpace S]
    [IrreducibleSpace ↥(Limits.pullback s (A.kummerCoverHom g))] :
    haveI : Etale (Limits.pullback.fst s (A.kummerCoverHom g) ≫ s) := by
      haveI : Etale (A.kummerCoverHom g) := by
        unfold kummerCoverHom
        have := ChowlaDraft.QuadraticCover.etale_coverHom h2 g.isUnit
        infer_instance
      infer_instance
    ∃ a b : ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
          (g : Γ(A.U, ⊤))))) ℓ)).obj.obj
        (Opposite.op (Scheme.Etale.mk (Limits.pullback.fst s (A.kummerCoverHom g) ≫ s))),
      LinearIndependent (ZMod ℓ) ![a, b] := by
  haveI : Etale (A.kummerCoverHom g) := by
    unfold kummerCoverHom
    have := ChowlaDraft.QuadraticCover.etale_coverHom h2 g.isUnit
    infer_instance
  haveI : IsFinite (A.kummerCoverHom g) := by
    unfold kummerCoverHom
    have := ChowlaDraft.QuadraticCover.isFinite_coverHom (G := (g : Γ(A.U, ⊤)))
    infer_instance
  haveI : Nonempty ↥(Limits.pullback s (A.kummerCoverHom g)) := inferInstance
  let σ : Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))) ⟶
      Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))) :=
    Spec.map (CommRingCat.ofHom (ChowlaDraft.QuadraticCover.signAut
      (G := (g : Γ(A.U, ⊤))) 1).toRingHom)
  have hσ : σ ≫ A.kummerCoverHom g = A.kummerCoverHom g := by
    unfold kummerCoverHom
    rw [← Category.assoc]
    congr 1
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (ChowlaDraft.QuadraticCover.signAut (G := (g : Γ(A.U, ⊤))) 1).commutes x
  obtain ⟨C, hC, h1, h2'⟩ := ChowlaDraft.KummerCore.exists_clopen_diagonal (A.kummerCoverHom g) σ hσ
    (fun W m hm => ChowlaDraft.QuadraticCover.isEmpty_of_comp_signAut_one _ h2 g.isUnit m hm) s
  exact ChowlaDraft.KummerCore.exists_linearIndependent_pair_unit_sections ℓ
    ((Stacks.EtaleCohomology.smallEtaleBaseChange (A.kummerCoverHom g)).obj
      (Scheme.Etale.mk (Limits.pullback.fst s (A.kummerCoverHom g) ≫ s))) C hC h1 h2'

/-- **Sheaf-theoretic core.** If `L ⊕ Λ ≅ π_*Λ` for the Kummer cover and `L = j^*M` becomes constant
on a finite étale irreducible `B → V`, then the Kummer cover pulled back to `B_U = B ×_V U` is
disconnected.  (Sketch: if `Y_B` were connected then `Γ(B_U, π_*Λ) = Λ` and
`Γ(Y_B, π_*Λ) = Λ²` (as `Y_B ×_{B_U} Y_B ≅ Y_B ⊔ Y_B`, `2` invertible), while `Λ ⊞ L|_{B_U}` has
sections `Λ ⊕ N` over both `B_U` and `Y_B` (`B_U`, `Y_B` connected, `L|_B` constant `N`):
`Λ ⊕ N ≅ Λ` forces `N = 0`, then `Λ ≅ Λ²`.) -/
theorem not_connectedSpace_pullback_of_constant (ℓ : ℕ) [Fact ℓ.Prime] (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L))
    (V : Scheme.{u}) (j : A.U ⟶ V) [IsOpenImmersion j]
    (M : EtaleModules.{u, 0} (ZMod ℓ) V)
    (hML : Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) j).obj M ≅ L))
    (W : V.Etale) [IrreducibleSpace W.left] [Etale W.hom]
    (N : ModuleCat.{u + 1} (ZMod ℓ))
    (hN : Nonempty ((constantSheaf (V.smallEtaleTopology.over W) (ModuleCat.{u + 1} (ZMod ℓ))).obj N ≅
      (V.smallEtaleTopology.overPullback (ModuleCat.{u + 1} (ZMod ℓ)) W).obj M)) :
    ¬ ConnectedSpace ↥(Limits.pullback (Limits.pullback.snd W.hom j) (A.kummerCoverHom g)) := by
  intro hconn
  have hπ : Etale (A.kummerCoverHom g) := by
    unfold kummerCoverHom
    have := ChowlaDraft.QuadraticCover.etale_coverHom h2 g.isUnit
    infer_instance
  obtain ⟨e⟩ := hL
  obtain ⟨eML⟩ := hML
  obtain ⟨hN'⟩ := hN
  let s := Limits.pullback.snd W.hom j
  obtain ⟨y⟩ := hconn.toNonempty
  have hne : Nonempty ↥(Limits.pullback W.hom j) := ⟨Limits.pullback.fst s (A.kummerCoverHom g) y⟩
  have hWirr : IrreducibleSpace ↥((𝟭 Scheme).obj W.left) := ‹IrreducibleSpace W.left›
  have hirr : IrreducibleSpace ↥(Limits.pullback W.hom j) :=
    (Limits.pullback.fst W.hom j).isOpenEmbedding.irreducibleSpace
  have hirrY : IrreducibleSpace ↥(Limits.pullback s (A.kummerCoverHom g)) :=
    A.irreducibleSpace_pullback_kummerCover g h2 _ s
  obtain ⟨a, b, hab⟩ := A.exists_linearIndependent_pair_pushforward_unit ℓ g h2 _ s
  let S' : A.U.Etale := Scheme.Etale.mk s
  have hS'irr : IrreducibleSpace S'.left := hirr
  let T' : A.U.Etale := Scheme.Etale.mk (Limits.pullback.fst s (A.kummerCoverHom g) ≫ s)
  have hT'irr : IrreducibleSpace T'.left := hirrY
  have hbcirr : IrreducibleSpace ((Stacks.EtaleCohomology.smallEtaleBaseChange
      (A.kummerCoverHom g)).obj S').left := hirrY
  let k : T' ⟶ S' := MorphismProperty.Over.homMk (P := (@Etale : MorphismProperty Scheme.{u}))
    (Q := ⊤) (Limits.pullback.fst s (A.kummerCoverHom g)) rfl trivial
  have hb := ChowlaDraft.KummerCore.bijective_restriction_of_constant j ℓ M L eML W N hN' S' T' k
    (Limits.pullback.fst W.hom j) Limits.pullback.condition
  exact ChowlaDraft.KummerCore.false_of_linearIndependent_pair ℓ (A.kummerCoverHom g) L e S' T' k
    hb.2 a b hab

/-- A finite type locally constant sheaf on an irreducible geometrically unibranch scheme becomes
constant on a finite étale irreducible surjective cover (`trivializedByPointedGaloisCovers`). -/
theorem exists_trivializing_cover (ℓ : ℕ) [Fact ℓ.Prime] (V : Scheme.{u}) [IrreducibleSpace V]
    (hV : IsGeometricallyUnibranch V) (M : EtaleModules.{u, 0} (ZMod ℓ) V)
    (hM : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} V.smallEtaleTopology
        (ZMod ℓ) M) :
    ∃ (W : V.Etale) (_ : IrreducibleSpace W.left) (_ : IsFinite W.hom)
      (_ : Surjective W.hom) (N : ModuleCat.{u + 1} (ZMod ℓ)),
      Nonempty ((constantSheaf (V.smallEtaleTopology.over W) (ModuleCat.{u + 1} (ZMod ℓ))).obj N ≅
        (V.smallEtaleTopology.overPullback (ModuleCat.{u + 1} (ZMod ℓ)) W).obj M) := by
  have hne : Nonempty V := IrreducibleSpace.toNonempty
  have hconn : ConnectedSpace V :=
    connectedSpace_iff_univ.2 (IrreducibleSpace.isIrreducible_univ V).isConnected
  let x : GeometricPoint V := GeometricPoint.ofPoint V (Classical.arbitrary V)
  obtain ⟨A, N, -, ⟨e⟩⟩ := trivializedByPointedGaloisCovers hV x (ZMod ℓ) M hM
  let G := A.etaleGaloisCovering hV
  have : IrreducibleSpace G.cover.left := G.irreducibleSpace
  have hfin : IsFinite A.obj.hom := A.obj.prop.1
  exact ⟨G.cover, this, hfin, inferInstance, N, ⟨e⟩⟩

/-- **Purity step (sheaf theory).**  In the situation of
`exists_extended_cover_of_lisse_of_normal`, the Kummer cover splits after pull-back to `B ×_V U` for
a pointed Galois cover `B ⟶ V` trivializing `M` (`trivializedByPointedGaloisCovers`). -/
theorem exists_split_pullback_of_lisse_of_normal (ℓ : ℕ) [Fact ℓ.Prime] (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L))
    (V : Scheme.{u}) [IsIntegral V] [IsNormal V] [IsLocallyNoetherian V]
    (j : A.U ⟶ V) [IsOpenImmersion j] (hj : DenseRange j)
    (M : EtaleModules.{u, 0} (ZMod ℓ) V)
    (hM : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} V.smallEtaleTopology
        (ZMod ℓ) M)
    (hML : Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) j).obj M ≅ L)) :
    ∃ (B : Scheme.{u}) (_ : IrreducibleSpace B) (b : B ⟶ V) (_ : IsFinite b) (_ : Etale b)
      (_ : Surjective b)
      (t : Limits.pullback b j ⟶ Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))),
      t ≫ A.kummerCoverHom g = Limits.pullback.snd b j := by
  obtain ⟨W, hB, hfin, hsurj, N, hN⟩ :=
    exists_trivializing_cover ℓ V (isGeometricallyUnibranch_of_isNormal) M hM
  obtain ⟨eML⟩ := hML
  have hUne : Nonempty A.U := hj.nonempty
  obtain ⟨u⟩ := hUne
  have het : Etale W.hom := W.prop
  have hB' : IrreducibleSpace ↥((𝟭 Scheme).obj W.left) := hB
  let b := W.hom
  obtain ⟨x, hx⟩ := hsurj.surj (j u)
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x u hx
  have hne : Nonempty ↥(Limits.pullback b j) := ⟨z⟩
  have hirr : IrreducibleSpace ↥(Limits.pullback b j) :=
    (Limits.pullback.fst b j).isOpenEmbedding.irreducibleSpace
  have hconn : ConnectedSpace ↥(Limits.pullback b j) := inferInstance
  have hnc := A.not_connectedSpace_pullback_of_constant ℓ g h2 L hL V j M ⟨eML⟩ W N hN
  obtain ⟨t, ht⟩ := A.exists_section_of_not_connectedSpace_pullback g h2 _ (Limits.pullback.snd b j) hnc
  exact ⟨W.left, hB, b, hfin, het, hsurj, t, ht⟩

/-- **Cover extension, abstract form.** Let `V` be a normal integral locally noetherian scheme and
`j : U ⟶ V` a dense open immersion.  If a lisse sheaf `M` on `V` restricts to the `(-1)`-part `L`
of the Kummer cover `y² = g` of `U`, then the cover extends to a finite étale cover `W → V`.
(Proof sketch: `π₁(U) → π₁(V)` is surjective (`surjective_galoisToFundamentalGroup`, `V` normal,
`U` dense), so the monodromy character `χ_M : π₁(V) → (ℤ/ℓ)ˣ` of the rank-one `M` satisfies
`χ_M² = 1` because `χ_M ∘ j_* = χ_L` and `χ_L² = 1`; hence `χ_M` is a `ℤ/2`-character of `π₁(V)`
and the associated `ℤ/2`-torsor cover `W → V` (`TorsorCharacter`) restricts on `U` to the cover with
character `χ_L = quadraticSign g`, i.e. to the Kummer cover.  For `ℓ = 2` the hypothesis forces the
cover to be trivial.) -/
theorem exists_extended_cover_of_lisse_of_normal (ℓ : ℕ) [Fact ℓ.Prime] (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L))
    (V : Scheme.{u}) [IsIntegral V] [IsNormal V] [IsLocallyNoetherian V]
    (j : A.U ⟶ V) [IsOpenImmersion j] (hj : DenseRange j)
    (M : EtaleModules.{u, 0} (ZMod ℓ) V)
    (hM : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} V.smallEtaleTopology
        (ZMod ℓ) M)
    (hML : Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) j).obj M ≅ L)) :
    ∃ (W : Scheme.{u}) (p : W ⟶ V)
      (q : Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))) ⟶ W),
      IsFinite p ∧ Etale p ∧ IsPullback q (A.kummerCoverHom g) p j := by
  obtain ⟨B, _, b, _, _, _, t, ht⟩ := A.exists_split_pullback_of_lisse_of_normal ℓ g h2 L hL V j hj M hM hML
  exact A.exists_extended_cover_of_split_pullback g h2 V j hj B b t ht

/-- **Cover extension (purity).** If a lisse sheaf `M` on `U_i'` restricts to the `(-1)`-part `L` of
the Kummer cover `y² = g` of `U`, then the cover extends to a finite étale cover `W → U_i'`:
`Spec Γ(U)[y]/(y²-g) = W ×_{U_i'} U`.  (See `exists_extended_cover_of_lisse_of_normal`.) -/
theorem exists_extended_cover_of_lisse (ℓ : ℕ) [Fact ℓ.Prime] (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤))) (i : Fin (r + 1))
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L))
    (M : EtaleModules.{u, 0} (ZMod ℓ) (A.opensWithout i).toScheme)
    (hM : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} (A.opensWithout i).toScheme.smallEtaleTopology
        (ZMod ℓ) M)
    (hML : Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) (A.incl i)).obj M ≅ L)) :
    ∃ (W : Scheme.{u}) (p : W ⟶ (A.opensWithout i).toScheme)
      (q : Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))) ⟶ W),
      IsFinite p ∧ Etale p ∧ IsPullback q (A.kummerCoverHom g) p (A.incl i) :=
  A.exists_extended_cover_of_lisse_of_normal ℓ g h2 L hL _ (A.incl i) (A.denseRange_incl i) M hM hML

/-- `D_+(f)` is affine for `f` homogeneous of positive degree. -/
lemma isAffine_basicOpen (f : MvPolynomial (Fin (t + 1)) K) (m : ℕ) (hf : f ∈ gradedPieces K t m)
    (hm : 0 < m) : IsAffine (Proj.basicOpen (gradedPieces K t) f).toScheme := by
  let e := Proj.basicOpenIsoSpec (gradedPieces K t) _ hf hm
  exact @IsAffine.of_isIso _ _ e.hom (Iso.isIso_hom e) _

/-- `U_i'` is affine (the complement of `r` hyperplanes in `ℙ^t`, or `ℙ^0` if `r = 0`). -/
instance isAffine_opensWithout (i : Fin (r + 1)) : IsAffine (A.opensWithout i).toScheme := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have ht : t = 0 := by have := A.le_r; omega
    have h : A.opensWithout i = Proj.basicOpen (gradedPieces K t) (A.formPoly i) := by
      apply TopologicalSpace.Opens.ext
      ext x
      show x ∈ Proj.basicOpen (gradedPieces K t) (∏ j ∈ Finset.univ.erase i, A.formPoly j) ↔
        x ∈ Proj.basicOpen (gradedPieces K t) (A.formPoly i)
      rw [Proj.mem_basicOpen, Proj.mem_basicOpen]
      have hI : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
      have hX : (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) K) ∉ x.asHomogeneousIdeal := by
        intro hx
        apply x.not_irrelevant_le
        intro a ha
        have key : a ∈ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) K)} := by
          rw [HomogeneousIdeal.mem_irrelevant_iff] at ha
          rw [show ({MvPolynomial.X 0} : Set (MvPolynomial (Fin (t + 1)) K)) =
            MvPolynomial.X '' {0} by simp, MvPolynomial.mem_ideal_span_X_image]
          intro m hm
          refine ⟨0, rfl, fun h0 => ?_⟩
          have hm0 : m = 0 := by
            ext k
            have : k = 0 := Fin.ext (by have := k.2; omega)
            subst this; simpa using h0
          subst hm0
          have h1 := congrArg (fun p : MvPolynomial _ _ => p.coeff 0) ha
          have h2 := MvPolynomial.mem_support_iff.1 hm
          rw [GradedRing.proj_apply] at h1
          have h3 : ((DirectSum.decompose (gradedPieces K t) a 0 :
              gradedPieces K t 0) : MvPolynomial (Fin (t + 1)) K) =
              MvPolynomial.homogeneousComponent 0 a :=
            MvPolynomial.decomposition.decompose'_apply a 0
          rw [h3, MvPolynomial.coeff_homogeneousComponent] at h1
          simp at h1
          exact h2 h1
        exact Ideal.span_le.2 (by simpa using hx) key
      have hne : A.formPoly i ∉ x.asHomogeneousIdeal := by
        intro hf
        have hf0 := A.formPoly_ne_zero i
        have e : A.formPoly i = MvPolynomial.C (A.form i 0) * MvPolynomial.X 0 := by
          subst ht; simp [formPoly]
        have hc : A.form i 0 ≠ 0 := fun h => hf0 (by rw [e, h]; simp)
        apply hX
        have : (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) K) =
            MvPolynomial.C (A.form i 0)⁻¹ * A.formPoly i := by
          rw [e, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc]; simp
        rw [this]
        exact Ideal.mul_mem_left _ _ hf
      have hne2 : ∏ j ∈ Finset.univ.erase i, A.formPoly j ∉ x.asHomogeneousIdeal := by
        have : Finset.univ.erase i = (∅ : Finset (Fin (r + 1))) := by
          subst hr; ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]; exact Fin.ext (by have := j.2; have := i.2; omega)
        rw [this, Finset.prod_empty]
        intro h1
        exact hI.ne_top ((Ideal.eq_top_iff_one _).2 h1)
      exact ⟨fun _ => hne, fun _ => hne2⟩
    rw [h]
    exact isAffine_basicOpen _ 1 (by simpa using A.formPoly_isHomogeneous i) Nat.one_pos
  · have hmem : ∏ j ∈ Finset.univ.erase i, A.formPoly j ∈ gradedPieces K t r := by
      have := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase i) A.formPoly (fun _ => 1)
        (fun j _ => A.formPoly_isHomogeneous j)
      simpa using this
    exact isAffine_basicOpen _ r hmem hr

/-- `Γ(U_i')` is a domain (`U_i'` is a non-empty open of the integral scheme `ℙ^t`). -/
instance isDomain_opensWithout (i : Fin (r + 1)) : IsDomain Γ((A.opensWithout i).toScheme, ⊤) := by
  haveI := A.nonempty_opensWithout i
  infer_instance

/-- Restriction `Γ(U_i') → Γ(U)` is injective (`U` is a non-empty open of the integral `U_i'`). -/
lemma injective_incl_appTop (i : Fin (r + 1)) : Function.Injective (A.incl i).appTop := by
  haveI : Nonempty A.U := (A.nonempty_opensOf Finset.univ).to_subtype
  have hne : Nonempty ((A.incl i) ''ᵁ (⊤ : A.U.Opens)) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty A.U)
    exact ⟨⟨(A.incl i) x, ⟨x, trivial, rfl⟩⟩⟩
  have h1 := map_injective_of_isIntegral (X := (A.opensWithout i).toScheme)
    (U := (A.incl i) ''ᵁ (⊤ : A.U.Opens)) (V := ⊤) (homOfLE le_top)
  have h2 := (A.incl i).appLE_appIso_inv (U := ⊤) (V := ⊤) (by simp)
  have h3 : Function.Injective ((A.incl i).appLE ⊤ ⊤ (by simp)) := by
    intro x y hxy
    apply h1
    have e2 : ∀ z, (((A.incl i).appIso ⊤).inv.hom ((A.incl i).appLE ⊤ ⊤ (by simp) z)) =
        ((A.opensWithout i).toScheme.presheaf.map (homOfLE le_top).op) z := fun z => by
      have := congrArg (fun f => f.hom z) h2
      exact this
    rw [← e2 x, ← e2 y, hxy]
  intro x y hxy
  apply h3
  exact hxy

/-- `2` is invertible on `U_i'` as soon as it is invertible on `U` (the characteristic is not `2`). -/
lemma isUnit_two_opensWithout (i : Fin (r + 1)) (h2 : IsUnit (2 : Γ(A.U, ⊤))) :
    IsUnit (2 : Γ((A.opensWithout i).toScheme, ⊤)) := by
  have key : ∀ {R R' : Type u} [CommRing R] [CommRing R'] (f : R →+* R'), f 2 = 2 :=
    fun f => map_ofNat f 2
  let ψ : K →+* Γ((A.opensWithout i).toScheme, ⊤) :=
    (((A.opensWithout i).ι ≫ ProjSpace.toSpec K t).appTop.hom).comp
      (Scheme.ΓSpecIso (.of K)).inv.hom
  have hK : IsUnit (2 : K) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hz : (2 : Γ((A.opensWithout i).toScheme, ⊤)) = 0 := by
      rw [← key ψ, h0, map_zero]
    have hS : (2 : Γ(A.U, ⊤)) = 0 := by
      rw [← key (A.incl i).appTop.hom, hz, map_zero]
    rw [hS] at h2
    have h3 : Subsingleton Γ(A.U, ⊤) := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 h2)
    have := (A.injective_incl_appTop i).subsingleton
    exact not_subsingleton Γ((A.opensWithout i).toScheme, ⊤) ‹_›
  have := hK.map ψ
  rwa [key ψ] at this

/-- **Algebraic part.** If the Kummer cover `y² = g` of `U` is the restriction of a finite étale
cover `W → U_i'` (`2` invertible), then `g = s² · h|_U` with `h` a unit of `U_i'`.  (Sketch: split
`p_*O_W = O ⊕ N` by the trace, `N` invertible with `N² ≅ O`; `Pic U_i' = 0` since `U_i'` is an open
of an affine space / the complement of `≥ 0` hyperplanes of `ℙ^t`, so `N ≅ O`, generated by `y'`
with `y'² = h` a unit of `U_i'`, and on `U`, `y' = s·y`.) -/
theorem exists_sq_mul_of_extended_cover (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤))) (i : Fin (r + 1))
    (W : Scheme.{u}) (p : W ⟶ (A.opensWithout i).toScheme)
    (q : Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))) ⟶ W)
    (hp : IsFinite p) (hpe : Etale p) (hpb : IsPullback q (A.kummerCoverHom g) p (A.incl i)) :
    ∃ (s : Γ(A.U, ⊤)) (h : Γ((A.opensWithout i).toScheme, ⊤)ˣ),
      (g : Γ(A.U, ⊤)) = s ^ 2 * (A.incl i).appTop (h : Γ((A.opensWithout i).toScheme, ⊤)) := by
  haveI : IsAffine W := isAffine_of_isAffineHom p
  have hpo := isPushout_appTop_of_isPullback hpb
  letI : Algebra Γ((A.opensWithout i).toScheme, ⊤) Γ(A.U, ⊤) := (A.incl i).appTop.hom.toAlgebra
  letI : Algebra Γ((A.opensWithout i).toScheme, ⊤) Γ(W, ⊤) := p.appTop.hom.toAlgebra
  letI : Algebra Γ(A.U, ⊤) Γ(Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))), ⊤) :=
    (A.kummerCoverHom g).appTop.hom.toAlgebra
  letI : Algebra Γ(W, ⊤) Γ(Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))), ⊤) :=
    q.appTop.hom.toAlgebra
  letI : Algebra Γ((A.opensWithout i).toScheme, ⊤)
      Γ(Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))), ⊤) :=
    (p.appTop ≫ q.appTop).hom.toAlgebra
  haveI : IsScalarTower Γ((A.opensWithout i).toScheme, ⊤) Γ(W, ⊤)
      Γ(Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))), ⊤) :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : IsScalarTower Γ((A.opensWithout i).toScheme, ⊤) Γ(A.U, ⊤)
      Γ(Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))), ⊤) :=
    IsScalarTower.of_algebraMap_eq fun x => congr($(hpo.w).hom x)
  haveI : Algebra.IsPushout Γ((A.opensWithout i).toScheme, ⊤) Γ(A.U, ⊤) Γ(W, ⊤)
      Γ(Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))), ⊤) :=
    (CommRingCat.isPushout_iff_isPushout.mp hpo).symm
  haveI : Module.Finite Γ((A.opensWithout i).toScheme, ⊤) Γ(W, ⊤) :=
    RingHom.finite_algebraMap.mp p.finite_appTop
  haveI : Algebra.Etale Γ((A.opensWithout i).toScheme, ⊤) Γ(W, ⊤) :=
    RingHom.etale_algebraMap.mp (HasRingHomProperty.appTop (P := @Etale) p hpe)
  have h2' : IsUnit (2 : Γ((A.opensWithout i).toScheme, ⊤)) := A.isUnit_two_opensWithout i h2
  have e : ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)) ≃ₐ[Γ(A.U, ⊤)]
      Γ(Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))), ⊤) :=
    { (Scheme.ΓSpecIso (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))).commRingCatIsoToRingEquiv.symm with
      commutes' := fun x => by
        apply (Scheme.ΓSpecIso (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))).commRingCatIsoToRingEquiv.injective
        refine (RingEquiv.apply_symm_apply _ _).trans ?_
        exact (A.ΓSpecIso_kummerCoverHom_appTop g x).symm }
  exact ChowlaDraft.QuadraticCover.exists_sq_mul_of_isPushout (B := Γ(W, ⊤))
    (A.injective_incl_appTop i) h2' (fun N _ _ _ => A.free_of_invertible_opensWithout i N) g e

/-- **Non-extension part.** If `g` has odd valuation along `H_i` and `L` is the `(-1)`-part of the
cover `y² = g`, then `L` does not extend to a lisse sheaf on `U_i'` (odd valuation ⇒ nontrivial
local monodromy at the generic point of `H_i`). -/
theorem not_extends_of_oddAlong (ℓ : ℕ) [Fact ℓ.Prime] (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤))) (i : Fin (r + 1)) (hg : A.OddAlong g i)
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L)) :
    ¬ ∃ M : EtaleModules.{u, 0} (ZMod ℓ) (A.opensWithout i).toScheme,
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} (A.opensWithout i).toScheme.smallEtaleTopology
        (ZMod ℓ) M ∧
      Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) (A.incl i)).obj M ≅ L) := by
  rintro ⟨M, hM, hML⟩
  obtain ⟨W, p, q, hp, hpe, hpb⟩ := A.exists_extended_cover_of_lisse ℓ g h2 i L hL M hM hML
  exact hg (A.exists_sq_mul_of_extended_cover g h2 i W p q hp hpe hpb)

/-- The sheaves fed in by MON/LOC/GEN: if `g` has odd valuation along every `H_i`, `2` is
invertible and `L` is the `(-1)`-part of the cover `y² = g`, then `L` is a Kummer sheaf
(e.g. `g = ∏ (ℓ_i/ℓ₀)^{e_i}` with all `e_i` odd). -/
theorem isKummerSheaf_of_oddAlong (ℓ : ℕ) [Fact ℓ.Prime] (g : Γ(A.U, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(A.U, ⊤))) (hg : ∀ i, A.OddAlong g i)
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L)) :
    A.IsKummerSheaf ℓ L :=
  ⟨A.isFiniteTypeLocallyConstant_of_cover ℓ g h2 L hL, ⟨g, h2, hL⟩,
    fun i => A.not_extends_of_oddAlong ℓ g h2 i (hg i) L hL⟩

end GenPosArrangement

end ChowlaDraft
