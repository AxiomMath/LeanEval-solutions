module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ProdKummerOrigin
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MilnorIndep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Concentration of `Rj_* L` on the boundary for a general-position arrangement

Let `A` be a general-position arrangement of hyperplanes in `ℙᵗ_K` with complement `U` and
`L` a (quadratic) Kummer sheaf on `U` (Sawin–Shusterman, Ann. Math. 2022, §2).  We show that
`Rj_* L` is concentrated away from the boundary in the following sense:

* `card_boundaryIdx_le`: at most `t` of the hyperplanes pass through a point of `ℙᵗ`;
* `exists_nbhd_isZero_stalk_rightDerived_restrict_of_kummerUnit` and
  `exists_nbhd_isZero_stalk_rightDerived_restrict`: every boundary point `x ∈ ℙᵗ ∖ U` has an
  open neighbourhood `V` on which all stalks of `R^q j_{V*}(L|_{V∩U})` vanish at geometric
  points outside `V ∩ U`, using étale-local coordinates (`LocalCoordinates`) and the
  Künneth-type vanishing for products of Kummer sheaves (`ProdKummerOrigin`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r) (ℓ : ℕ)
attribute [local instance] HasDerivedCategory.standard
variable {A ℓ}
variable [Fact ℓ.Prime] [IsAlgClosed K] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : K))
  {L : EtaleModules.{u, 0} (ZMod ℓ) A.U}
include hℓ2 hℓK

/-- Étale-local vanishing at a boundary
point `x ∈ ℙ^t ∖ U`: there is an open neighbourhood `V ∋ x` such that, for the restriction
`j_V : V ∩ U → V` and `L|_{V ∩ U}`, all stalks of `R^q j_{V*}(L|_{V∩U})` vanish at all geometric
points of `V` outside `V ∩ U`.

Proof: `exists_localCoordinates` gives `V`, `φ : V → 𝔸^t` étale with
`V ∩ U = φ⁻¹(𝔾_m^m × 𝔸^{t-m})` (`1 ≤ m = |boundaryIdx x| ≤ t`) and
`g = (∏_k x_k^{e_{ι k}})·u`, `u` a unit on `V`.  As all `e_i` are odd,
`L|_{V∩U} ≅ L_{(∏ x_k)·u}` ≅ `(⊠_k L_χ(x_k)) ⊗ M` with `M` the Kummer sheaf of `u` (lisse on `V`).
Then (a) `Rj_*(⊠_k L_χ(x_k))` has zero stalks at points of `𝔸^t` with some `x_k = 0`
(Künneth / K1 `isZero_stalk_rightDerived_pullback_of_isQuadraticKummerSheaf`, one coordinate at a
time; note the intermediate `j_{1!}L_χ ⊠ …` is not lisse so a ULA/Künneth step is needed), and
(b) smooth base change along `φ` plus the projection formula for the lisse factor `M`. -/
theorem exists_nbhd_isZero_stalk_rightDerived_restrict_of_kummerUnit {i0 : Fin (r + 1)}
    (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ)
        (A.kummerCoverHom (A.kummerUnitU i0))).obj
      (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
        (A.kummerUnitU i0 : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L))
    (x : Arrangement.ProjSpace K t) (hx : x ∉ Set.range A.ι.base)
    (hI : (A.boundaryIdx x).card ≤ t) :
    ∃ V : (Arrangement.ProjSpace K t).Opens, x ∈ V ∧
      ∀ (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ V.toScheme),
        Set.range z.base ⊆ (Set.range (A.ι ∣_ V).base)ᶜ →
        IsZero ((smallEtaleStalkAb z).obj
          (((smallEtalePushforwardAb (A.ι ∣_ V)).rightDerived q).obj
            ((smallEtalePullbackAb (A.ι ⁻¹ᵁ V).ι).obj
              ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L)))) := by
  by_cases h2K : IsUnit (2 : K)
  swap
  · -- degenerate case: `2 = 0` in `K` while `2` is a unit in `Γ(U)`, so `U` is empty
    haveI : IsEmpty A.U := LocalModel.isEmpty_of_unit_of_zero (R := Γ(A.U, ⊤)) (S := K) (Scheme.toSpecΓ A.U) A.toSpec 2
      h2 (by
        by_contra h0
        exact h2K (by simpa using (isUnit_iff_ne_zero.2 (by simpa using h0) : IsUnit (2 : K))))
    refine ⟨⊤, trivial, fun q Ω _ _ z _ => ?_⟩
    haveI : IsEmpty (A.ι ⁻¹ᵁ ⊤).toScheme :=
      ⟨fun y => isEmptyElim (show A.U from (A.ι ⁻¹ᵁ ⊤).ι.base y)⟩
    exact Functor.map_isZero _ (Functor.map_isZero _ (LocalModel.isZero_sheaf_smallEtale_of_isEmpty _ _))
  obtain ⟨V, hxV, m, X, p, hp, h, hh, P, jP, a, b, L₀, hL₀, hlift, sq1, sq2, ⟨e⟩⟩ :=
    A.exists_smoothKummerModel hℓ2 h2 hL x hx hI
  refine ⟨V, hxV, ?_⟩
  have hodd : Odd ℓ := (Fact.out : ℓ.Prime).odd_of_ne_two hℓ2
  obtain ⟨hT, hC⟩ := stalkVanishing_prodKummer K (Fact.out : ℓ.Prime).pos hℓK hodd h2K m hL₀
  haveI : IsLocallyNoetherian (𝔸(ULift.{u} (Fin m); Spec (.of K))) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin m); Spec (.of K)) ↘ Spec (.of K))
  have h1 := hC.pullback_of_smooth sq2 hT
  have h2 := h1.of_iso e.symm
  have hu : IsUnit (ℓ : Γ(V.toScheme, ⊤)) := by
    have := hℓK.map ((V.ι ≫ Arrangement.ProjSpace.toSpec K t).appTop.hom.comp
      (Scheme.ΓSpecIso (.of K)).inv.hom)
    simpa using this
  have hF : Stacks.EtaleCohomology.HasTorsionOrdersInvertibleOn V.toScheme
      ((smallEtalePullbackAb (A.ι ⁻¹ᵁ V).ι).obj
        ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L)) :=
    hasTorsionOrdersInvertibleOn_of_nsmul_eq_zero (Fact.out : ℓ.Prime).pos hu _
      (Stacks.EtaleCohomology.zsmul_eq_zero_of_additive (smallEtalePullbackAb (A.ι ⁻¹ᵁ V).ι)
        _ (ℓ : ℤ) ((Stacks.Cohomology.ZModSheaf.zsmul_id_eq_zero_iff _ _).1 (by
          rw [natCast_zsmul]; exact nsmul_id_forgetZMod_eq_zero ℓ A.U L)))
  exact StalkVanishing.of_pullback_of_smooth sq1 hF (fun z => hlift z) h2

omit hℓ2 hℓK in
/-- `|boundaryIdx x| ≤ t`: at most `t` of the (general position) hyperplanes pass
through a point of `ℙ^t` (otherwise `t+1` linearly independent forms would vanish at `x`). -/
theorem card_boundaryIdx_le (x : Arrangement.ProjSpace K t) : (A.boundaryIdx x).card ≤ t := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hsI, hs⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  have hmem : ∀ i ∈ s, A.formPoly i ∈ x.asHomogeneousIdeal.toIdeal := by
    intro i hi
    have h := hsI hi
    simp only [boundaryIdx, Finset.mem_filter, Finset.mem_univ, true_and,
      opensOf_singleton, chart, Proj.mem_basicOpen, not_not] at h
    exact h
  have hli := A.genPos s hs.le
  haveI : Nonempty s := ⟨⟨_, Finset.card_pos.1 (by omega) |>.choose_spec⟩⟩
  have htop : Submodule.span K (Set.range fun i : s => A.form i) = ⊤ := by
    refine hli.span_eq_top_of_card_eq_finrank ?_
    simp [hs]
  have hX : ∀ j, (MvPolynomial.X j : MvPolynomial (Fin (t + 1)) K) ∈
      x.asHomogeneousIdeal.toIdeal := by
    intro j
    have hj : (Pi.single j (1 : K) : Fin (t + 1) → K) ∈
        Submodule.span K (Set.range fun i : s => A.form i) := by rw [htop]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hj
    have : (MvPolynomial.X j : MvPolynomial (Fin (t + 1)) K) =
        ∑ i : s, MvPolynomial.C (c i) * A.formPoly i := by
      simp only [formPoly, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ k, ∑ i : s, MvPolynomial.C (c i) * (MvPolynomial.C (A.form i k) *
          (MvPolynomial.X k : MvPolynomial (Fin (t + 1)) K)) =
          MvPolynomial.C ((Pi.single j (1 : K) : Fin (t + 1) → K) k) * MvPolynomial.X k := by
        intro k
        rw [← hc]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
          Finset.sum_mul, mul_assoc]
      simp only [this]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_apply, hk]
      · simp
    rw [this]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hmem i i.2)
  refine x.not_irrelevant_le fun a ha => ?_
  have h0 : a.coeff 0 = 0 := by
    have := (HomogeneousIdeal.mem_irrelevant_iff _ a).1 ha
    have h2 : MvPolynomial.homogeneousComponent 0 a = 0 := by
      rw [GradedRing.proj_apply] at this
      rw [← MvPolynomial.decomposition.decompose'_apply]
      exact_mod_cast this
    rw [MvPolynomial.homogeneousComponent_zero] at h2
    simpa using h2
  have : a ∈ Ideal.span ((MvPolynomial.X : Fin (t + 1) → MvPolynomial (Fin (t + 1)) K) ''
      (Set.univ)) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl; exact (MvPolynomial.mem_support_iff.1 hm) h0
    by_contra hall
    push Not at hall
    exact hm0 (Finsupp.ext fun i => by simpa using hall i (Set.mem_univ _))
  refine Ideal.span_le.2 ?_ this
  rintro _ ⟨j, -, rfl⟩
  exact hX j

omit hℓ2 hℓK in
/-- **Square classes for the cover isomorphism.** If the cover isomorphism holds for `g`, it holds
for `g' = g * u²`, `u` a unit of `Γ(U)`. -/
theorem nonempty_cover_of_sq (g g' u : Γ(A.U, ⊤)ˣ) (hg : (g' : Γ(A.U, ⊤)) = g * (u : Γ(A.U, ⊤)) ^ 2)
    (h : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L)) :
    Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g')).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g' : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L) := by
  obtain ⟨e0⟩ := h
  let φ := KummerBridge.sqAlgEquiv (G := (g : Γ(A.U, ⊤))) u (g' : Γ(A.U, ⊤)) hg
  let e : Spec (.of (ChowlaDraft.QuadraticCover.Ring (g' : Γ(A.U, ⊤)))) ⟶
      Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤)))) :=
    Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom)
  haveI : IsIso e := inferInstanceAs
    (IsIso (Spec.map (RingEquiv.toCommRingCatIso φ.toRingEquiv).hom))
  have hc : A.kummerCoverHom g' = e ≫ A.kummerCoverHom g := by
    unfold kummerCoverHom
    rw [← Category.assoc]
    congr 1
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact (φ.commutes a).symm
  refine ⟨?_ ≪≫ e0⟩
  rw [hc]
  exact ((etaleModuleDirectImageComp (ZMod ℓ) e (A.kummerCoverHom g) _ rfl).app _).symm ≪≫
    (etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).mapIso
      (unitSheafDirectImageIsoOfIsIso ℓ e)

omit hℓ2 hℓK in
/-- Square classes of `Γ(U)ˣ` for the arrangement: a unit `g` of `Γ(U)` which has
odd valuation along every `H_i` is the canonical Kummer unit modulo squares.
Sketch: `Γ(U)ˣ = {c · ∏_{i ≠ i0} (ℓ_i/ℓ_{i0})^{a_i}}` (`Γ(U)` is a localisation of the polynomial
ring `Γ(D₊(ℓ_{i0})) = K[x_1..x_t]` at the `ℓ_i/ℓ_{i0}`, pairwise non-associate primes), `c ∈ Kˣ` is a
square (`K` algebraically closed), and the valuation of `g` along `H_i` has the parity of `a_i`
(`i ≠ i0`) resp. of `∑ a_i` (`i = i0`): if `a_i` is even, `g = s² h` with `s = (ℓ_i/ℓ_{i0})^{a_i/2}`
and `h` a unit on `U_i'`. All `a_i`, `e_i` odd and `∑ e_i` even give that `g / kummerUnit` is a
constant times a square. -/
theorem exists_sq_mul_kummerUnitU (g : Γ(A.U, ⊤)ˣ) (hg : ∀ i, A.OddAlong g i) (i0 : Fin (r + 1)) :
    ∃ u : Γ(A.U, ⊤)ˣ, (A.kummerUnitU i0 : Γ(A.U, ⊤)) = g * (u : Γ(A.U, ⊤)) ^ 2 := by
  obtain ⟨u, hu⟩ := A.exists_sq_mul_prod_unitU g hg i0
  refine ⟨u, ?_⟩
  have h : A.kummerUnitU i0 = ∏ k ∈ Finset.univ.erase i0, A.unitU k i0 ^ A.exponent k := by
    simp only [kummerUnitU, kummerUnit, unitU, map_prod, map_zpow]
  rw [h, hu]
  simp

omit hℓ2 hℓK in
/-- `U ⊂ U_i'` is the base change of the affine inclusion: the pullback of the cover
`y² = h` of `U_i'` along `incl i` is the cover `y² = h|_U` of `U`. -/
theorem exists_isPullback_kummerCoverHom_incl (i : Fin (r + 1))
    (h : Γ((A.opensWithout i).toScheme, ⊤)ˣ) :
    ∃ g' : Spec (.of (ChowlaDraft.QuadraticCover.Ring
        (Units.map (A.incl i).appTop.hom.toMonoidHom h : Γ(A.U, ⊤)ˣ).val)) ⟶
        Spec (.of (ChowlaDraft.QuadraticCover.Ring (h : Γ((A.opensWithout i).toScheme, ⊤)))),
      IsPullback g'
        (A.kummerCoverHom (Units.map (A.incl i).appTop.hom.toMonoidHom h))
        (ChowlaDraft.QuadraticCover.coverHom (h : Γ((A.opensWithout i).toScheme, ⊤)) ≫
          (A.opensWithout i).toScheme.isoSpec.inv) (A.incl i) := by
  let V := (A.opensWithout i).toScheme
  let φ0 : Γ(V, ⊤) ⟶ Γ(A.U, ⊤) := (A.incl i).appTop
  obtain ⟨g', hg'⟩ := ChowlaDraft.KummerBridge.exists_isPullback_coverHom
    (G := (h : Γ(V, ⊤))) φ0.hom
  have t : IsPullback (𝟙 _) (ChowlaDraft.QuadraticCover.coverHom (h : Γ(V, ⊤)))
      (ChowlaDraft.QuadraticCover.coverHom (h : Γ(V, ⊤)) ≫ V.isoSpec.inv) V.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have sq1 := hg'.paste_horiz t
  have hnat : A.U.isoSpec.hom ≫ Spec.map φ0 = A.incl i ≫ V.isoSpec.hom :=
    (Scheme.toSpecΓ_naturality (A.incl i)).symm
  refine ⟨g', IsPullback.of_iso sq1 (Iso.refl _) (Iso.refl _) A.U.isoSpec.symm (Iso.refl _)
    ?_ ?_ ?_ ?_⟩
  · simp; try rfl
  · simp [kummerCoverHom]; try rfl
  · simp; try rfl
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [← cancel_mono V.isoSpec.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hnat]; simp

omit hℓ2 hℓK in
/-- The `(-1)`-part of a finite étale double cover `y² = h` of the affine `U_i'` is lisse. -/
theorem isFiniteTypeLocallyConstant_cokernel_unit_opensWithout (i : Fin (r + 1))
    (h : Γ((A.opensWithout i).toScheme, ⊤)ˣ) (h2 : IsUnit (2 : Γ((A.opensWithout i).toScheme, ⊤))) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      (A.opensWithout i).toScheme.smallEtaleTopology (ZMod ℓ)
      (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ)
        (ChowlaDraft.QuadraticCover.coverHom (h : Γ((A.opensWithout i).toScheme, ⊤)) ≫
          (A.opensWithout i).toScheme.isoSpec.inv)).unit.app
        (ExtensionTorsor.unitSheaf (X := (A.opensWithout i).toScheme) ℓ))) := by
  let V := (A.opensWithout i).toScheme
  let π : Spec (.of (ChowlaDraft.QuadraticCover.Ring (h : Γ(V, ⊤)))) ⟶ V :=
    ChowlaDraft.QuadraticCover.coverHom (h : Γ(V, ⊤)) ≫ V.isoSpec.inv
  have hunit : ∀ S : Scheme.{u}, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      S.smallEtaleTopology (ZMod ℓ) (ExtensionTorsor.unitSheaf (X := S) ℓ) := fun S =>
    Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_of_constant.{u, u + 1, 0, 0}
      S.smallEtaleTopology (ZMod ℓ)
      (E := ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))
      ((ModuleCat.isFG_iff _).2 (Module.Finite.equiv (ULift.moduleEquiv (R := ZMod ℓ)).symm))
      (Iso.refl _)
  have : IsFinite π := by
    have := ChowlaDraft.QuadraticCover.isFinite_coverHom (G := (h : Γ(V, ⊤)))
    infer_instance
  have : Etale π := by
    have := ChowlaDraft.QuadraticCover.etale_coverHom h2 h.isUnit
    infer_instance
  have hP : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1, u, u + 1, 0} (ZMod ℓ)
      V.smallEtaleTopology
      ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) π).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
          (h : Γ(V, ⊤))))) ℓ)) :=
    Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_finiteEtalePushforward_modules.{u, 0, 0}
      π (ZMod ℓ) _ (hunit _)
  have hB : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      V.smallEtaleTopology (ZMod ℓ) ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) π).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) π).obj (ExtensionTorsor.unitSheaf (X := V) ℓ))) :=
    ObjectProperty.prop_of_iso _
      ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) π).mapIso
        (unitSheafInverseImageIso (ℓ := ℓ) π)).symm hP
  exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{u, u + 1, 0, 0}
    V.smallEtaleTopology (ZMod ℓ) _ (hunit _) hB

omit hℓK in
/-- **(/, modulo cancellation)** Converse of `not_extends_of_oddAlong`: if `g` has even valuation along
`H_i` (`g = s² h` with `h` a unit of `U_i'`), then `L` (the `(-1)`-part of `y² = g`) extends to a lisse
sheaf on `U_i'`, namely the `(-1)`-part of the cover `y² = h` of `U_i'` (`2` invertible).
Sketch: `Spec Γ(U)[y]/(y²-g) ≅ Spec Γ(U)[y]/(y²-h|_U)` (`y ↦ s y`, `nonempty_cover_of_sq`-style, but
over `U` with `g = h s²`), and the cover `y² = h` of `U_i'` is finite étale (`QuadraticCover.etale_coverHom`),
so `M := coker(Λ → π_* Λ)` is lisse (`isFiniteTypeLocallyConstant_of_cover`) and restricts to `L`
by base change of finite pushforward along the open immersion `incl i`. -/
theorem exists_extension_of_not_oddAlong (g : Γ(A.U, ⊤)ˣ) (h2 : IsUnit (2 : Γ(A.U, ⊤)))
    (i : Fin (r + 1)) (hn : ¬ A.OddAlong g i)
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring (g : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L)) :
    ∃ M : EtaleModules.{u, 0} (ZMod ℓ) (A.opensWithout i).toScheme,
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
        (A.opensWithout i).toScheme.smallEtaleTopology (ZMod ℓ) M ∧
      Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) (A.incl i)).obj M ≅ L) := by
  classical
  obtain ⟨s, h, hsh⟩ := not_not.1 hn
  let V := (A.opensWithout i).toScheme
  let φ0 : Γ(V, ⊤) ⟶ Γ(A.U, ⊤) := (A.incl i).appTop
  let g'' : Γ(A.U, ⊤)ˣ := Units.map φ0.hom.toMonoidHom h
  have hs : IsUnit s := by
    have hu : IsUnit (s ^ 2 * φ0 (h : Γ(V, ⊤))) := hsh ▸ g.isUnit
    exact (isUnit_pow_iff two_ne_zero).1 (IsUnit.mul_iff.1 hu).1
  obtain ⟨u0, rfl⟩ := hs
  have hg : (g'' : Γ(A.U, ⊤)) = g * ((u0⁻¹ : Γ(A.U, ⊤)ˣ) : Γ(A.U, ⊤)) ^ 2 := by
    have e : (u0 : Γ(A.U, ⊤)) * ((u0⁻¹ : Γ(A.U, ⊤)ˣ) : Γ(A.U, ⊤)) = 1 := u0.mul_inv
    rw [hsh]
    show φ0 (h : Γ(V, ⊤)) = _
    linear_combination (-(φ0 (h : Γ(V, ⊤))) * ((u0 : Γ(A.U, ⊤)) * ((u0⁻¹ : Γ(A.U, ⊤)ˣ) : Γ(A.U, ⊤)) + 1)) * e
  obtain ⟨hL''⟩ := A.nonempty_cover_of_sq g g'' u0⁻¹ hg hL
  have h2'' : IsUnit (2 : Γ(A.U, ⊤)) := h2
  let π : Spec (.of (ChowlaDraft.QuadraticCover.Ring (h : Γ(V, ⊤)))) ⟶ V :=
    ChowlaDraft.QuadraticCover.coverHom (h : Γ(V, ⊤)) ≫ V.isoSpec.inv
  have h2V : IsUnit (2 : Γ(V, ⊤)) := A.isUnit_two_opensWithout i h2
  refine ⟨Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) π).unit.app
      (ExtensionTorsor.unitSheaf (X := V) ℓ)),
    A.isFiniteTypeLocallyConstant_cokernel_unit_opensWithout i h h2V, ?_⟩
  obtain ⟨g', sq⟩ := A.exists_isPullback_kummerCoverHom_incl i h
  obtain ⟨e₁⟩ := ChowlaDraft.KummerBridge.nonempty_inverseImage_cokernel_unit_iso (ZMod ℓ)
    π (A.incl i) g' (A.kummerCoverHom g'') sq (ExtensionTorsor.unitSheaf (X := V) ℓ)
  let e₂ : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (A.incl i)).obj
      (ExtensionTorsor.unitSheaf (X := V) ℓ) ≅ ExtensionTorsor.unitSheaf (X := A.U) ℓ :=
    (etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) (A.incl i)).app
      (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))
  let e₃ := e₁ ≪≫ Limits.cokernel.mapIso _ _ e₂
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g'') ⋙
      etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom g'')).mapIso e₂)
    ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (A.kummerCoverHom g'')).unit.naturality
      e₂.hom).symm
  obtain ⟨e₄⟩ := A.nonempty_cokernel_unit_iso_of_cover (ℓ := ℓ) (L := L) hℓ2 g'' h2'' ⟨hL''⟩
  exact ⟨((etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) (A.incl i)).app _).symm ≪≫
    e₃ ≪≫ e₄⟩

omit hℓK in
/-- A Kummer sheaf of the arrangement is the Kummer sheaf of the canonical unit
`kummerUnit i0 = ∏_{i ≠ i0} (ℓ_i/ℓ_{i0})^{e_i}` (a double cover tame along `H_i` with local monodromy
`-1` exactly for odd `e_i`; the `ramified` axiom forces the cover unit `g` to be `kummerUnit`
modulo squares). -/
theorem IsKummerSheaf.nonempty_cover_kummerUnit (hL : A.IsKummerSheaf ℓ L) (i0 : Fin (r + 1)) :
    Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ)
        (A.kummerCoverHom (A.kummerUnitU i0))).obj
      (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
        (A.kummerUnitU i0 : Γ(A.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L) := by
  obtain ⟨g, h2, hcov⟩ := hL.cover
  have hodd : ∀ i, A.OddAlong g i := fun i => by
    by_contra hn
    obtain ⟨M, hM, hML⟩ := A.exists_extension_of_not_oddAlong (ℓ := ℓ) (L := L) hℓ2 g h2 i hn hcov
    exact hL.ramified i ⟨M, hM, hML⟩
  obtain ⟨u, hu⟩ := A.exists_sq_mul_kummerUnitU g hodd i0
  exact A.nonempty_cover_of_sq g _ u hu hcov

/-- Étale-local vanishing of the higher direct images of a Kummer sheaf `L` of a general-position
arrangement at a boundary point `x ∈ ℙᵗ ∖ U`: there is an open neighbourhood `V ∋ x` such that for
`j_V : V ∩ U → V` all stalks of `R^q j_{V*}(L|_{V∩U})` vanish at geometric points of `V` outside
`V ∩ U`. This is the key local input to the concentration statement of Sawin–Shusterman, §2. -/
theorem exists_nbhd_isZero_stalk_rightDerived_restrict (hL : A.IsKummerSheaf ℓ L)
    (x : Arrangement.ProjSpace K t) (hx : x ∉ Set.range A.ι.base) :
    ∃ V : (Arrangement.ProjSpace K t).Opens, x ∈ V ∧
      ∀ (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ V.toScheme),
        Set.range z.base ⊆ (Set.range (A.ι ∣_ V).base)ᶜ →
        IsZero ((smallEtaleStalkAb z).obj
          (((smallEtalePushforwardAb (A.ι ∣_ V)).rightDerived q).obj
            ((smallEtalePullbackAb (A.ι ⁻¹ᵁ V).ι).obj
              ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L)))) :=
  exists_nbhd_isZero_stalk_rightDerived_restrict_of_kummerUnit hℓ2 hℓK
    (by obtain ⟨_, h2, _⟩ := hL.cover; exact h2) (hL.nonempty_cover_kummerUnit hℓ2 ⟨0, by omega⟩) x hx (A.card_boundaryIdx_le x)

/-- Stalk vanishing at the boundary of `ℙ^t` itself (with `jc = ℙ^t`). -/
theorem isZero_stalk_rightDerived_boundary_proj (hL : A.IsKummerSheaf ℓ L) (q : ℕ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ Arrangement.ProjSpace K t)
    (hw : Set.range w.base ⊆ (Set.range A.ι.base)ᶜ) :
    IsZero ((smallEtaleStalkAb w).obj
      (((smallEtalePushforwardAb A.ι).rightDerived q).obj
        ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L))) := by
  obtain ⟨V, hxV, hV⟩ := exists_nbhd_isZero_stalk_rightDerived_restrict hℓ2 hℓK hL
    (w.base (default : Spec (.of Ω))) (fun ⟨a, ha⟩ => hw ⟨default, rfl⟩ ⟨a, ha⟩)
  have hwV : Set.range w.base ⊆ (V : Set (Arrangement.ProjSpace K t)) := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p default]; exact hxV
  let z : Spec (.of Ω) ⟶ V.toScheme := IsOpenImmersion.lift V.ι w (by rw [Scheme.Opens.range_ι]; exact hwV)
  have hz : z ≫ V.ι = w := IsOpenImmersion.lift_fac _ _ _
  rw [← hz]
  refine isZero_stalk_rightDerived_of_restrict A.ι _
    (hasTorsionOrdersInvertibleOn_forget hℓK L) V q z (hV q z ?_)
  rintro _ ⟨p, rfl⟩ ⟨a, ha⟩
  refine hw ⟨p, rfl⟩ ⟨(A.ι ⁻¹ᵁ V).ι a, ?_⟩
  have h1 := Scheme.Hom.comp_apply (A.ι ∣_ V) V.ι a
  rw [morphismRestrict_ι, ha] at h1
  rw [← hz, Scheme.Hom.comp_apply]
  rw [Scheme.Hom.comp_apply] at h1
  exact h1.symm.symm

/-- The stalks of `R^q j_* L` vanish at every geometric point of the
compactification `ℙ^t ⊃ U` outside `U`.  (Restricted to the standard compactification `jc ≅ ℙ^t`
(`e`, `he`): for an arbitrary compactification it is false — blow up a point on exactly two
hyperplanes; `L` extends across the exceptional divisor since `(-1)^{e₁+e₂} = 1`.)
Reduces to `isZero_stalk_rightDerived_boundary_proj` by transport along `e`. -/
theorem isZero_stalk_rightDerived_boundary (hL : A.IsKummerSheaf ℓ L)
    (jc : CompactificationOf (Over.mk A.toSpec)) (e : jc.space ≅ Arrangement.ProjSpace K t)
    (he : jc.immersion ≫ e.hom = A.ι) (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (w : Spec (.of Ω) ⟶ jc.space) (hw : Set.range w.base ⊆ (Set.range jc.immersion.base)ᶜ) :
    IsZero ((smallEtaleStalkAb w).obj
      (((smallEtalePushforwardAb jc.immersion).rightDerived q).obj
        ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L))) := by
  refine isZero_stalk_rightDerived_of_comp_iso A.ι jc.immersion e he _ q w
    (isZero_stalk_rightDerived_boundary_proj hℓ2 hℓK hL q (w ≫ e.hom) ?_)
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  refine hw ⟨a, rfl⟩ ⟨b, ?_⟩
  have h1 : e.hom.base (jc.immersion.base b) = e.hom.base (w a) := by
    rw [← Scheme.Hom.comp_apply, he]; exact hb
  exact (Scheme.Hom.homeomorph e.hom).injective h1

/-- **Step 1** (étale-local coordinates + SS21-K1): `Rj_* L` has zero restriction to the boundary
`Z` of the compactification, i.e. `j_! L ≅ Rj_* L`.  Reduces (stalks detect zero) to
`isZero_stalk_rightDerived_boundary`, which uses étale-local coordinates and K1. -/
theorem isZero_boundary_pushforward (hL : A.IsKummerSheaf ℓ L)
    (jc : CompactificationOf (Over.mk A.toSpec)) (e : jc.space ≅ Arrangement.ProjSpace K t)
    (he : jc.immersion ≫ e.hom = A.ι) {Z : Scheme.{u}} (z : Z ⟶ jc.space)
    [IsClosedImmersion z] (hz : Set.range z.base = (Set.range jc.immersion.base)ᶜ) :
    IsZero ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) z).mapDerivedCategoryPlus.obj
      ((etaleModuleDerivedDirectImage.{u, 0} (ZMod ℓ) jc.immersion).obj (A.sheafComplex ℓ L))) :=
  isZero_boundary_of_isZero_stalks hℓ2 hℓK L jc z hz fun q _ _ _ w hw =>
    isZero_stalk_rightDerived_boundary hℓ2 hℓK hL jc e he q w hw

omit [Fact ℓ.Prime] [IsAlgClosed K] hℓ2 hℓK in
/-- The standard compactification `U ⊂ ℙ^t` of the arrangement complement exists as a
`CompactificationOf` (`ℙ^t → Spec K` is proper: `Proj` of a finitely generated graded algebra;
`A.ι` is an open immersion; Stacks `CompactificationOf.ofProper`-style constructors in
`Trace/ProperCohomologyExtComparison.lean` / `Duality/CompactlySupportedCohomology/CompactificationShriek.lean`). -/
theorem exists_projCompactification :
    ∃ (jc : CompactificationOf (Over.mk A.toSpec)) (e : jc.space ≅ Arrangement.ProjSpace K t),
      jc.immersion ≫ e.hom = A.ι := by
  haveI : IsProper (Arrangement.ProjSpace.toSpec K t) := by
    unfold Arrangement.ProjSpace.toSpec
    have hb : Function.Bijective
        (algebraMap K (Arrangement.gradedPieces K t 0)) := by
      refine ⟨fun a b h => ?_, ?_⟩
      · have := congrArg Subtype.val h
        simpa [MvPolynomial.algebraMap_eq] using this
      · rintro ⟨x, hx⟩
        have hx' : x ∈ (1 : Submodule K (MvPolynomial (Fin (t + 1)) K)) := by
          simpa [Arrangement.gradedPieces] using hx
        obtain ⟨k, hk⟩ := Submodule.mem_one.1 hx'
        exact ⟨k, Subtype.ext hk⟩
    haveI : IsIso (CommRingCat.ofHom (algebraMap K (Arrangement.gradedPieces K t 0))) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hb
    haveI : IsScalarTower K (Arrangement.gradedPieces K t 0)
        (MvPolynomial (Fin (t + 1)) K) :=
      ⟨fun b x a => by
        rw [Algebra.smul_def b x, Algebra.smul_def b (x • a), mul_smul]
        rw [Algebra.smul_def]
        rfl⟩
    haveI : Algebra.FiniteType (Arrangement.gradedPieces K t 0) (MvPolynomial (Fin (t + 1)) K) :=
      Algebra.FiniteType.of_restrictScalars_finiteType K _ _
    have h0 : IsProper (Proj.toSpecZero (Arrangement.gradedPieces K t)) := inferInstance
    haveI : IsIso (Spec.map (CommRingCat.ofHom
        (algebraMap K (Arrangement.gradedPieces K t 0)))) := inferInstance
    have h2 : IsProper (Spec.map (CommRingCat.ofHom
        (algebraMap K (Arrangement.gradedPieces K t 0)))) := inferInstance
    exact MorphismProperty.comp_mem _ _ _ h0 h2
  refine ⟨⟨StructuredArrow.mk (Y := Over.mk (Arrangement.ProjSpace.toSpec K t))
      (Over.homMk A.ι rfl), (inferInstance : IsOpenImmersion A.ι), ‹_›⟩, Iso.refl _, ?_⟩
  simp [CompactificationOf.immersion]

omit [IsAlgClosed K] hℓ2 hℓK in
/-- **Independence of the compactification** (Stacks 0F7I) for the arrangement complement:
`H^j_c(U, L)` computed through two compactifications agree.  From Stacks
`derivedLowerShriekCompactificationIso` (as in `Kummer.HcIsoOfCompactification`, KummerSheafTransport.lean;
`L` is `ℓ`-torsion). -/
theorem nonempty_compactCohomology_iso_compactCohomology
    (jc jc' : CompactificationOf (Over.mk A.toSpec)) (j : ℤ) :
    Nonempty (A.compactCohomology ℓ L jc j ≅ A.compactCohomology ℓ L jc' j) := by
  have hK : isTorsionPlus.{u, 0} (ZMod ℓ) A.U (A.sheafComplex ℓ L) :=
    fun _ => isTorsionEtaleModule_of_natCast_eq_zero (ZMod ℓ) ℓ (Fact.out : ℓ.Prime).pos
      (ZMod.natCast_self ℓ) _
  exact ⟨(DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) j).mapIso
    ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of K))).mapIso
      ((derivedLowerShriekCompactificationIso A.toSpec jc jc' (ZMod ℓ)).app ⟨_, hK⟩))⟩

/-- **Step 2** for the standard compactification `ℙ^t`. -/
theorem Hc_iso_H_proj (hL : A.IsKummerSheaf ℓ L) (jc : CompactificationOf (Over.mk A.toSpec))
    (e : jc.space ≅ Arrangement.ProjSpace K t) (he : jc.immersion ≫ e.hom = A.ι) (j : ℤ) :
    Nonempty (A.compactCohomology ℓ L jc j ≅ A.cohomology ℓ L j) := by
  let C : TopologicalSpace.Closeds jc.space :=
    ⟨(Set.range jc.immersion.base)ᶜ, (jc.immersion.isOpenEmbedding.isOpen_range).isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hz : Set.range I.subschemeι.base = (Set.range jc.immersion.base)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal C
  exact Hc_iso_H_of_isZero_boundary K A.toSpec ℓ jc (A.sheafComplex ℓ L) I.subschemeι hz
    (isZero_boundary_pushforward hℓ2 hℓK hL jc e he I.subschemeι hz) j

/-- **Step 2**: `H^j_c(U, L) ≅ H^j(U, L)` (any compactification). -/
theorem Hc_iso_H (hL : A.IsKummerSheaf ℓ L) (jc : CompactificationOf (Over.mk A.toSpec)) (j : ℤ) :
    Nonempty (A.compactCohomology ℓ L jc j ≅ A.cohomology ℓ L j) := by
  obtain ⟨jc', e, he⟩ := A.exists_projCompactification
  obtain ⟨e₁⟩ := nonempty_compactCohomology_iso_compactCohomology (ℓ := ℓ) (L := L) jc jc' j
  obtain ⟨e₂⟩ := Hc_iso_H_proj hℓ2 hℓK hL jc' e he j
  exact ⟨e₁ ≪≫ e₂⟩

end GenPosArrangement

end ChowlaDraft
