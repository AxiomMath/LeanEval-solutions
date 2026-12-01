module

public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Boundary
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MilnorIndep
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.SpecialFibre
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.MilnorChart
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.MilnorPoint

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# N1-data, d7: Milnor fibres at the bad points

For a bad point `x = (h₀, 0)`: the Milnor fibre of `X → S` at `x` equals that of `pencilMap : 𝔸^{t+1} → 𝔸¹`
at `badPoint h₀` (both are `X_(x) ×_S η̄` with the same strict henselization `X_(x)`: the affine chart
`𝔸^{t+1} ⊂ ℙ^t` is open, and `S → 𝔸¹` is the strict henselization), with the same restricted sheaf
(`K|_{𝔸^{t+1}} = extByZeroKummer (pencilNorm αs f t)`); hence `≅ Kummer.Hmil`; independence of the
`MilnorChoice` by `hmil_choice_indep` (moved upstream to `LocalModel/MilnorIndep.lean`).

Structure: `milnorLocal` follows from
* `cohomology_milnorFibreData_indep` (X-side independence of the choice `m`), and
* `exists_milnorFibreData_iso_Hmil` (for one particular `m₀` and one `MilnorChoice`, the iso with `Hmil`),
and `hmil_choice_indep` (Kummer side).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace LocalModel
namespace PencilData

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The residue field of the image in `X` of the bad point of `Z` is separably closed (it is `k`). -/
theorem isSepClosed_residueField_badPointX {αs : Multiset k} (f : Polynomial k) {t : ℕ} (h₀ : BadSet αs f t) :
    IsSepClosed ((famX k αs f t).residueField (famι k αs f t (badPointZ k αs f t h₀))) := by
  rw [badPointZ_fst]
  exact isSepClosed_residueField_badPointX_of_badSet k αs f t h₀

/-- For a nonzero prime `p` of a discrete valuation ring `R`, the stalk of `Spec R` at `p` is a
Noetherian discrete valuation ring. -/
theorem spec_stalk_dvr (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (p : PrimeSpectrum R) (hp : p.asIdeal ≠ ⊥) :
    IsNoetherianRing ↥((Spec (CommRingCat.of R)).presheaf.stalk p) ∧
    ∃ _ : IsDomain ↥((Spec (CommRingCat.of R)).presheaf.stalk p),
      IsDiscreteValuationRing ↥((Spec (CommRingCat.of R)).presheaf.stalk p) := by
  have := p.isPrime
  let e : Localization.AtPrime p.asIdeal ≃+* ↥((Spec (CommRingCat.of R)).presheaf.stalk p) :=
    (Spec.stalkIso (CommRingCat.of R) p).commRingCatIsoToRingEquiv.symm
  have hdom : IsDomain ↥((Spec (CommRingCat.of R)).presheaf.stalk p) := e.symm.toMulEquiv.isDomain _
  have hdvr := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (A := R) hp (Localization.AtPrime p.asIdeal)
  exact ⟨isNoetherianRing_of_ringEquiv _ e, hdom, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e⟩

set_option backward.isDefEq.respectTransparency false in
/-- The stalk map of an isomorphism of schemes is an isomorphism. -/
theorem isIso_stalkMap_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (x : X) : IsIso (e.hom.stalkMap x) := by
  haveI : IsOpenImmersion e.hom := inferInstance
  haveI : LocallyRingedSpace.IsOpenImmersion e.hom.toLRSHom := inferInstance
  exact inferInstanceAs <| IsIso (e.hom.toLRSHom.stalkMap x)

/-- A geometric point of `S` over a closed point: the strict henselization of `S` at it has a unique
point over the generic point of `S` (`S` is the spectrum of a DVR by `exists_trait`). -/
theorem strictHenselization_baseS_eq_of_generic (B : BigEtaleSite.{u}) (hS : B.Contains (baseS k))
    (s : GeometricPoint (baseS k)) (hs : IsClosed {s.hom (IsLocalRing.closedPoint s.residueField)})
    (q q' : strictHenselization B (baseS k) hS s)
    (hq : IsGenericPoint (strictHenselizationToBase B (baseS k) hS s q) (Set.univ : Set (baseS k)))
    (hq' : IsGenericPoint (strictHenselizationToBase B (baseS k) hS s q') (Set.univ : Set (baseS k))) :
    q = q' := by
  obtain ⟨R, hRd, hRv, -, -, ⟨e⟩⟩ := exists_trait k
  set y := s.hom (IsLocalRing.closedPoint s.residueField) with hy
  have hmax : (e.hom y).asIdeal.IsMaximal := by
    have h1 : IsClosed ({e.hom y} : Set (Spec R)) := by
      have := (e.hom.homeomorph).isClosedMap _ hs
      simpa [Set.image_singleton] using this
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 h1
  have hne : (e.hom y).asIdeal ≠ ⊥ := by
    intro h
    rw [h] at hmax
    exact IsDiscreteValuationRing.not_isField R (Ring.isField_iff_maximal_bot.2 hmax)
  have hnotgen : ¬ IsGenericPoint y (Set.univ : Set (baseS k)) := by
    intro hg
    obtain ⟨x, hx⟩ := e.hom.homeomorph.surjective (⟨⊥, Ideal.isPrime_bot⟩ : ↥(Spec R))
    have h1 : x ∈ closure {y} := by
      rw [hg.def]; trivial
    have h2 := image_closure_subset_closure_image e.hom.continuous ⟨_, h1, rfl⟩
    rw [Set.image_singleton] at h2
    have h3 : (⟨⊥, Ideal.isPrime_bot⟩ : ↥(Spec R)) ∈ closure {e.hom y} := by
      rw [← hx]; exact h2
    exact hne (le_bot_iff.mp ((PrimeSpectrum.le_iff_mem_closure _ _).2 h3))
  have hsd : IsNoetherianRing ↥((baseS k).presheaf.stalk y) ∧
      ∃ _ : IsDomain ↥((baseS k).presheaf.stalk y),
        IsDiscreteValuationRing ↥((baseS k).presheaf.stalk y) := by
    obtain ⟨h1, hd, h3⟩ := spec_stalk_dvr R (e.hom y) hne
    haveI := hd
    haveI : IsIso (e.hom.stalkMap y) := isIso_stalkMap_of_iso e y
    let g : ↥((Spec (CommRingCat.of R)).presheaf.stalk (e.hom y)) ≃+* ↥((baseS k).presheaf.stalk y) :=
      (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
    haveI hdt : IsDomain ↥((baseS k).presheaf.stalk y) := g.symm.toMulEquiv.isDomain _
    exact ⟨isNoetherianRing_of_ringEquiv _ g, hdt,
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing g⟩
  obtain ⟨h1, hd, h3⟩ := hsd
  haveI := h1
  haveI := hd
  haveI := h3
  have hgen := fun q hq => strictHenselization_eq_bot_of_generic B (baseS k) hS s hnotgen q hq
  exact PrimeSpectrum.ext ((hgen q hq).trans (hgen q' hq').symm)

/-- Two geometric points of the strict henselization of the base `S` (a DVR) lying over the
generic point of `S` have the same image (the strict henselization of `S` at the image of `z` is a
DVR, whose generic point is unique; cf. `LocalModel.strictHenselization_eq_of_generic`).
(Sub-task of.) -/
theorem geometricPoint_hom_default_eq_of_generic
    {αs : Multiset k} (f : Polynomial k) {t : ℕ}
    {c : famZ k αs f t} (m : VanishingCycles.MilnorFibreData (f := famF k αs f t) (η := baseη k)
      (famι k αs f t) (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t) c)
    (t' : GeometricPoint (strictHenselization (famSite k αs f t) (baseS k)
      (famSite_containsS k αs f t) ((m.z.map (famι k αs f t)).map (famF k αs f t))))
    (e' : t'.source ≅ _)
    (he' : t'.hom ≫ strictHenselizationToBase (famSite k αs f t) (baseS k)
      (famSite_containsS k αs f t) ((m.z.map (famι k αs f t)).map (famF k αs f t)) =
        e'.hom ≫ baseη k) :
    t'.hom default = m.t.hom default := by
  have hclosed : IsClosed (singleton (((m.z.map (famι k αs f t)).map (famF k αs f t)).hom
      (IsLocalRing.closedPoint ((m.z.map (famι k αs f t)).map (famF k αs f t)).residueField)) :
        Set _) := by
    have hsub : Subsingleton (Spec (CommRingCat.of k)) := inferInstance
    have hy : ((m.z.map (famι k αs f t)).map (famF k αs f t)).hom
        (IsLocalRing.closedPoint ((m.z.map (famι k αs f t)).map (famF k αs f t)).residueField) =
        specialPoint k (Classical.arbitrary (Spec (CommRingCat.of k))) := by
      have key : ∀ p : ↥(Spec (CommRingCat.of ((m.z.map (famι k αs f t)).map (famF k αs f t)).residueField)),
          ((m.z.map (famι k αs f t)).map (famF k αs f t)).hom p =
          famF k αs f t (famι k αs f t (m.z.hom p)) := fun p => rfl
      refine (key _).trans ?_
      rw [← Scheme.Hom.comp_apply, pullback.condition]
      exact congrArg (specialPoint k) (Subsingleton.elim _ _)
    have hr : Set.range (specialPoint k) = {specialPoint k (Classical.arbitrary _)} := by
      ext p
      constructor
      · rintro ⟨a, rfl⟩
        exact congrArg (specialPoint k) (Subsingleton.elim _ _)
      · intro hp
        exact ⟨_, hp.symm⟩
    rw [hy, ← hr]
    exact (isClosedImmersion_specialPoint k).isClosedEmbedding.isClosed_range
  have hgen : ∀ (t₀ : GeometricPoint (strictHenselization (famSite k αs f t) (baseS k)
      (famSite_containsS k αs f t) ((m.z.map (famι k αs f t)).map (famF k αs f t))))
      (e₀ : t₀.source ≅ baseT k)
      (he₀ : t₀.hom ≫ strictHenselizationToBase (famSite k αs f t) (baseS k)
        (famSite_containsS k αs f t) ((m.z.map (famι k αs f t)).map (famF k αs f t)) =
          e₀.hom ≫ baseη k),
      IsGenericPoint (strictHenselizationToBase (famSite k αs f t) (baseS k)
        (famSite_containsS k αs f t) ((m.z.map (famι k αs f t)).map (famF k αs f t))
        (t₀.hom default)) (Set.univ : Set (baseS k)) := by
    intro t₀ e₀ he₀
    have := baseη_isGenericPoint k (e₀.hom default)
    rwa [← Scheme.Hom.comp_apply, ← he₀, Scheme.Hom.comp_apply] at this
  exact strictHenselization_baseS_eq_of_generic _ _ _ hclosed _ _ (hgen t' e' he')
    (hgen m.t m.e m.he)

/-- **Change of the geometric generic point `t`** (z, site fixed) on the Milnor fibre of the family
at a bad point: `H^i(F_x, K)` is invariant under extension of algebraically closed fields
(`T` is a single geometric generic point, `e, e'` two identifications of the sources of `t, t'`
with it; both `t, t'` hit the unique generic point of the strict henselization of `S`).
(Sub-task of; compare `cohomologyGroup_vanishingCyclesFibre_congr_geometricPoint`.) -/
theorem cohomology_milnorFibreData_indep_t (hℓK : IsUnit (ℓ : k))
    {αs : Multiset k} (f : Polynomial k) {t : ℕ} (h₀ : BadSet αs f t)
    (m : VanishingCycles.MilnorFibreData (f := famF k αs f t) (η := baseη k) (famι k αs f t)
      (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t)
      (badPointZ k αs f t h₀))
    (t' : GeometricPoint (strictHenselization (famSite k αs f t) (baseS k)
      (famSite_containsS k αs f t) ((m.z.map (famι k αs f t)).map (famF k αs f t))))
    (e' : t'.source ≅ _)
    (he' : t'.hom ≫ strictHenselizationToBase (famSite k αs f t) (baseS k)
      (famSite_containsS k αs f t) ((m.z.map (famι k αs f t)).map (famF k αs f t)) =
        e'.hom ≫ baseη k) (i : ℤ) :
    Nonempty (VanishingCycles.cohomologyGroup m.fibre
        (VanishingCycles.MilnorFibreData.restrict (famF k αs f t) (baseη k) (famι k αs f t) m
          (famK k αs f t ℓ)) i ≃+
      VanishingCycles.cohomologyGroup
        (VanishingCycles.MilnorFibreData.fibre (famF k αs f t) (baseη k) (famι k αs f t) (hX := famSite_containsX k αs f t)
          (hS := famSite_containsS k αs f t)
          { m with t := t', e := e', he := he' })
        (VanishingCycles.MilnorFibreData.restrict (famF k αs f t) (baseη k) (famι k αs f t) (hX := famSite_containsX k αs f t)
          (hS := famSite_containsS k αs f t)
          { m with t := t', e := e', he := he' } (famK k αs f t ℓ)) i) := by
  have h := geometricPoint_hom_default_eq_of_generic f m t' e' he'
  obtain ⟨t'', v, v', hv, hv'⟩ := exists_common_geometricPoint m.t t' h
  let g : famX k αs f t ⟶ Spec (CommRingCat.of k) :=
    famF k αs f t ≫ baseToLine k ≫ Spec.map (CommRingCat.ofHom (Polynomial.C (R := k)))
  obtain ⟨e1⟩ := cohomologyGroup_vanishingCyclesFibre_comp_general (ℓ := ℓ) (famF k αs f t)
    (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t)
    (m.z.map (famι k αs f t)) g hℓK (famK k αs f t ℓ) (famK_killed k αs f t ℓ) (famK_isGE k αs f t ℓ)
    m.t t'' v hv i
  obtain ⟨e2⟩ := cohomologyGroup_vanishingCyclesFibre_comp_general (ℓ := ℓ) (famF k αs f t)
    (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t)
    (m.z.map (famι k αs f t)) g hℓK (famK k αs f t ℓ) (famK_killed k αs f t ℓ) (famK_isGE k αs f t ℓ)
    t' t'' v' hv' i
  exact ⟨(e1.symm ≪≫ e2).addCommGroupIsoToAddEquiv⟩

/-- **d7(iv), X-side.** The cohomology of the Milnor fibre of `X → S` at the bad point, with coefficients
in `K`, does not depend on the choice of `MilnorFibreData` (geometric points `z`, `t`; the big site is fixed).
(Same argument as `hmil_indep_site` / `hmil_indep_geometricGeneric`, SGA 4½.) -/
theorem cohomology_milnorFibreData_indep (hℓK : IsUnit (ℓ : k))
    {αs : Multiset k} (f : Polynomial k) {t : ℕ} (h₀ : BadSet αs f t)
    (m m' : VanishingCycles.MilnorFibreData (f := famF k αs f t) (η := baseη k) (famι k αs f t)
      (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t)
      (badPointZ k αs f t h₀)) (i : ℤ) :
    Nonempty (VanishingCycles.cohomologyGroup m.fibre
        (VanishingCycles.MilnorFibreData.restrict (famF k αs f t) (baseη k) (famι k αs f t) m
          (famK k αs f t ℓ)) i ≃+
      VanishingCycles.cohomologyGroup m'.fibre
        (VanishingCycles.MilnorFibreData.restrict (famF k αs f t) (baseη k) (famι k αs f t) m'
          (famK k αs f t ℓ)) i) := by
  classical
  have hz1 : m.z.LiesOver (badPointZ k αs f t h₀) := by
    have h := Set.mem_range_self (f := m.z.hom) default
    rw [m.hz] at h; exact h
  have hz2 : m'.z.LiesOver (badPointZ k αs f t h₀) := by
    have h := Set.mem_range_self (f := m'.z.hom) default
    rw [m'.hz] at h; exact h
  obtain ⟨φX, φS, hbX, hbS, hsq⟩ := exists_strictHenselization_iso_of_sepClosed
    (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t) (famF k αs f t)
    (m.z.map (famι k αs f t)) (m'.z.map (famι k αs f t)) (famι k αs f t (badPointZ k αs f t h₀))
    (by show famι k αs f t (m.z.hom default) = _; rw [hz1])
    (by show famι k αs f t (m'.z.hom default) = _; rw [hz2]) (isSepClosed_residueField_badPointX f h₀)
  let t₁ := m'.t.map φS.hom
  have he₁ : t₁.hom ≫ strictHenselizationToBase (famSite k αs f t) (baseS k)
      (famSite_containsS k αs f t) ((m.z.map (famι k αs f t)).map (famF k αs f t)) =
        m'.e.hom ≫ baseη k := by
    show (m'.t.hom ≫ φS.hom) ≫ _ = _
    rw [Category.assoc, hbS]; exact m'.he
  obtain ⟨e₁⟩ := nonempty_cohomologyGroup_fibre_iso (famF k αs f t) (famSite k αs f t)
    (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t)
    (famSite_containsX k αs f t) (famSite_containsS k αs f t) (m.z.map (famι k αs f t))
    (m'.z.map (famι k αs f t)) m'.t t₁ φX.hom φS.hom hsq hbX rfl (famK k αs f t ℓ) i
  obtain ⟨e₂⟩ := cohomology_milnorFibreData_indep_t (ℓ := ℓ) hℓK f h₀ m t₁ m'.e he₁ i
  exact ⟨e₂.trans e₁.symm.addCommGroupIsoToAddEquiv⟩

/-- The Kummer sheaf compatibility on the chart: `ψ'⁻¹ L ≅ L_G` for `ψ' : U_G ⟶ 𝒰`. -/
theorem nonempty_derivedPullback_famL_iso_milnor (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ} :
    Nonempty ((smallEtaleDerivedPullbackAb (Spec.map (CommRingCat.ofHom (milnorPsi k αs f t hnd)))).obj
        (famL k αs f t ℓ) ≅
      kummerComplex ℓ (pencilNorm αs f t) hk) := by
  obtain ⟨e⟩ := ChowlaAndTwinPrimeOverFqT.nonempty_inverseImage_kummerSheafN_iso ℓ
    (milnorPsi k αs f t hnd) _ _
    (show milnorPsi k αs f t hnd (algebraMap _ _ (Pencil.pencilNorm k f (gOf k αs) t)) =
      algebraMap _ _ (pencilNorm αs f t) from by
        rw [milnorPsi, IsLocalization.Away.lift, IsLocalization.lift_eq, RingHom.comp_apply,
          chartRho_pencilNorm k αs f t hnd])
  let e₁ := (etaleModuleForgetPullbackAbIso.{u} (ZMod ℓ)
    (Spec.map (CommRingCat.ofHom (milnorPsi k αs f t hnd)))).app
    (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ (algebraMap (Pencil.FibreRing k t)
      (Pencil.AffineRing k f (gOf k αs) t) (Pencil.pencilNorm k f (gOf k αs) t)))
  let e₂ := (etaleModuleForgetAb (ZMod ℓ) (Kummer.U k (pencilNorm αs f t))).mapIso e
  exact ⟨((smallEtalePullbackAb (Spec.map (CommRingCat.ofHom (milnorPsi k αs f t hnd)))).mapDerivedCategorySingleFunctor
      0).app _ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso (e₁ ≪≫ e₂)⟩

/-- `j_! K_G = extByZeroKummer`. -/
noncomputable def derivedExtensionByZeroKummerIso (hk : ringChar k ≠ 2) {n : ℕ}
    (G : MvPolynomial (Fin (n + 1)) k) :
    (Pencil.derivedExtensionByZeroAb (Kummer.openImm G)).obj (kummerComplex ℓ G hk) ≅
      Kummer.extByZeroKummer ℓ hk G :=
  ((Functor.mapDerivedCategorySingleFunctor (extensionByZero.{u, 0} (Kummer.openImm G)) 0).app _) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((etaleModuleForgetExtensionByZeroIso.{u, 0} (ZMod ℓ) (Kummer.openImm G)).app
        (Kummer.kummerSheaf k ℓ G hk)).symm

/-- `K|_C ≅ g'⁻¹ extByZeroKummer`. -/
theorem nonempty_milnorChart_K (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ} :
    Nonempty ((smallEtaleDerivedPullbackAb (milnorChartHom k αs f t)).obj (famK k αs f t ℓ) ≅
      (smallEtaleDerivedPullbackAb (pullback.fst (Kummer.pencilMap t k) (baseToLine k))).obj
        (Kummer.extByZeroKummer ℓ hk (pencilNorm αs f t))) := by
  obtain ⟨e₁⟩ := nonempty_derivedPullback_extensionByZero_iso (pencilC k αs f t).j
    (milnorPsiX k αs f t) (Kummer.openImm (pencilNorm αs f t))
    (Spec.map (CommRingCat.ofHom (milnorPsi k αs f t hnd))) (isPullback_milnorPsiX k αs f t hnd)
  obtain ⟨e₂⟩ := nonempty_derivedPullback_famL_iso_milnor (ℓ := ℓ) hk hnd f (t := t)
  have e₃ : (smallEtaleDerivedPullbackAb (milnorPsiX k αs f t)).obj (famK₀ k αs f t ℓ) ≅
      Kummer.extByZeroKummer ℓ hk (pencilNorm αs f t) :=
    e₁.app (famL k αs f t ℓ) ≪≫ (Pencil.derivedExtensionByZeroAb _).mapIso e₂ ≪≫
      derivedExtensionByZeroKummerIso (ℓ := ℓ) hk _
  refine ⟨?_⟩
  refine ((Functor.mapDerivedCategoryCompIsoOfIso
      (smallEtalePullbackAbCompIso (milnorChartHom k αs f t)
        (pullback.fst (pencilC k αs f t).π (baseToPencilBase k)))).symm.app _) ≪≫
    eqToIso (congrArg (fun m => (smallEtaleDerivedPullbackAb m).obj (famK₀ k αs f t ℓ))
      (milnorChartHom_comp_fst_eq k αs f t)) ≪≫
    (Functor.mapDerivedCategoryCompIsoOfIso
      (smallEtalePullbackAbCompIso (pullback.fst (Kummer.pencilMap t k) (baseToLine k))
        (milnorPsiX k αs f t))).app _ ≪≫ (smallEtaleDerivedPullbackAb _).mapIso e₃

/-- **d7(i), (iii). The affine chart `𝔸^{t+1}_S ⊂ X` at the bad point.** There is an open immersion
`c : C ⟶ X` from `C = 𝔸^{t+1} ×_{𝔸¹} S` (given by a cartesian square `g'`, `c ≫ f'`) containing the bad
point `badPointX h₀` as the preimage of `badPoint h₀ ∈ 𝔸^{t+1}`, and `K|_C ≅ g'^* extByZeroKummer
(pencilNorm αs f t)` (the pencil norm restricted to `c₁ = 1` is `LocalModel.pencilNorm`; `j_!` and the
Kummer sheaf commute with base change; compare `exists_specialFibre_chart`,
`nonempty_derivedPullback_extensionByZero_iso`, `nonempty_derivedPullback_famL_iso`). -/
theorem exists_milnorChart (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ} (h₀ : BadSet αs f t) :
    ∃ (C : Scheme.{u}) (c : C ⟶ famX k αs f t) (g' : C ⟶ Kummer.affSpace t k) (_ : IsOpenImmersion c)
      (w : C), IsPullback g' (c ≫ famF k αs f t) (Kummer.pencilMap t k) (baseToLine k) ∧
      c w = badPointX k αs f t h₀ ∧ g' w = Kummer.closedPt t (badPoint h₀.1) ∧
      Nonempty ((smallEtaleDerivedPullbackAb c).obj (famK k αs f t ℓ) ≅
        (smallEtaleDerivedPullbackAb g').obj (Kummer.extByZeroKummer ℓ hk (pencilNorm αs f t))) := by
  obtain ⟨w, hw₁, hw₂⟩ := exists_milnorChart_point k αs f t h₀
  exact ⟨milnorChart k t, milnorChartHom k αs f t, pullback.fst _ _, inferInstance, w,
    isPullback_milnorChartHom_famF k αs f t, hw₁, hw₂, nonempty_milnorChart_K (ℓ := ℓ) hk hnd f⟩

open Stacks.EtaleCohomology VanishingCycles in
/-- Cohomology of a doubly pulled back complex: `a^* b^* K ≅ (a ≫ b)^* K`. -/
noncomputable def cohomologyGroupPullbackComp {F Y Z : Scheme.{u}} (a : F ⟶ Y) (b : Y ⟶ Z)
    (K : smallEtaleDerivedCategory Z) (i : ℤ) :
    cohomologyGroup F ((smallEtaleDerivedPullbackAb a).obj ((smallEtaleDerivedPullbackAb b).obj K)) i ≅
      cohomologyGroup F ((smallEtaleDerivedPullbackAb (a ≫ b)).obj K) i :=
  (DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso ((smallEtaleDerivedGlobalSections F).mapIso
    ((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso a b)).app K))

/-- The structure map `S ⟶ 𝔸¹` of the strict henselization sends generic points to the generic point. -/
theorem baseToLine_isGenericPoint [IsAlgClosed k] (q : baseS k)
    (hq : IsGenericPoint q (Set.univ : Set (baseS k))) :
    IsGenericPoint (baseToLine k q) (Set.univ : Set (Kummer.affLine k)) := by
  obtain ⟨h1, h2, h3⟩ := stalk_zeroPoint_dvr k
  haveI := h1
  haveI := h2
  haveI := h3
  obtain ⟨hd, -⟩ := isDomain_and_isDiscreteValuationRing_etaleLocalRing (lineSite k) (Kummer.affLine k)
    (lineSite_contains k) (zeroPoint k)
  set x := (zeroPoint k).hom (IsLocalRing.closedPoint (zeroPoint k).residueField)
  set f := structureSheafStalkFromLocalRing (lineSite k) (Kummer.affLine k) (lineSite_contains k) (zeroPoint k)
  have hinj : Function.Injective f :=
    structureSheafStalkFromLocalRing_injective (lineSite k) (Kummer.affLine k) (lineSite_contains k) (zeroPoint k)
  have hq0 : q = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum
      ↥(etaleLocalRing (lineSite k) (Kummer.affLine k) (lineSite_contains k) (zeroPoint k))) := by
    have h1 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum
      ↥(etaleLocalRing (lineSite k) (Kummer.affLine k) (lineSite_contains k) (zeroPoint k))) ∈ closure {q} := by
      rw [hq.def]; trivial
    exact PrimeSpectrum.ext (le_bot_iff.mp ((PrimeSpectrum.le_iff_mem_closure _ _).2 h1))
  have hcomap : (Ideal.comap f (⊥ : Ideal _)) = ⊥ := by
    refine bot_unique fun r hr => ?_
    rw [Ideal.mem_comap, Ideal.mem_bot] at hr
    rw [Ideal.mem_bot]
    exact hinj (by rw [hr, map_zero])
  have h1 : Spec.map (CommRingCat.ofHom f) q =
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ↥((Kummer.affLine k).presheaf.stalk x)) := by
    rw [hq0]; exact PrimeSpectrum.ext hcomap
  have e : baseToLine k q = (Kummer.affLine k).fromSpecStalk x (Spec.map (CommRingCat.ofHom f) q) := rfl
  rw [e, h1]
  obtain ⟨w, hw⟩ : genericPoint (Kummer.affLine k) ∈ Set.range ((Kummer.affLine k).fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec (Kummer.affLine k)).specializes (Set.mem_univ x)
  have hsp : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ↥((Kummer.affLine k).presheaf.stalk x)) ⤳ w :=
    (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  have hsp' := hw ▸ hsp.map ((Kummer.affLine k).fromSpecStalk x).continuous
  have : (Kummer.affLine k).fromSpecStalk x ⟨⊥, Ideal.isPrime_bot⟩ = genericPoint (Kummer.affLine k) :=
    (hsp'.antisymm ((genericPoint_spec (Kummer.affLine k)).specializes (Set.mem_univ _))).eq
  rw [this]
  exact genericPoint_spec _

open Stacks.EtaleCohomology VanishingCycles in
/-- The morphism of strict henselizations of the base attached to a cartesian square lies over the
map `g` of the square. -/
theorem baseChangeStrictHenselizationMap_comp_toBase (B : BigEtaleSite.{u}) {X S S' X' : Scheme.{u}}
    (hS : B.Contains S) (hS' : B.Contains S') {f : X ⟶ S} {g : S' ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ S'}
    (sq : IsPullback g' f' f g) (x' : GeometricPoint X') :
    baseChangeStrictHenselizationMap B hS hS' sq x' ≫
        strictHenselizationToBase B S hS ((x'.map g').map f) =
      strictHenselizationToBase B S' hS' (x'.map f') ≫ g := by
  have key : ∀ {s t : GeometricPoint S} (e : s = t) {T : Type u} [CommRing T]
      (φ : ↥(etaleLocalRing B S hS s) →+* T),
      Spec.map (CommRingCat.ofHom (etaleLocalRingHomCongr B hS e φ)) ≫ strictHenselizationToBase B S hS t =
        Spec.map (CommRingCat.ofHom φ) ≫ strictHenselizationToBase B S hS s := by
    intro s t e T _ φ
    subst e; rfl
  unfold baseChangeStrictHenselizationMap baseChangeEtaleLocalRingHom
  rw [key]
  exact strictHenselizationSquareMap_comp B hS' hS g (x'.map f')

open Stacks.EtaleCohomology VanishingCycles in
/-- **The square of étale local rings of the chart is a pushout** (Stacks 0GIP (2)): `S = Spec 𝒪^{sh}_{𝔸¹,0}`
is the limit of the affine étale neighbourhoods of `0` in `𝔸¹`, which are étale hence locally of finite
type and locally quasi-finite, with affine transition maps. Valid for any big site `B` containing the
four schemes. -/
theorem isPushout_etaleLocalRingHom_chart (B : BigEtaleSite.{u}) {n : ℕ} {C : Scheme.{u}}
    (hA : B.Contains (Kummer.affSpace n k)) (hL : B.Contains (Kummer.affLine k))
    (hS : B.Contains (baseS k)) (hC : B.Contains C)
    (g' : C ⟶ Kummer.affSpace n k) (h : C ⟶ baseS k)
    (hsq : IsPullback g' h (Kummer.pencilMap n k) (baseToLine k)) (x' : GeometricPoint C) :
    IsPushout (CommRingCat.ofHom (baseChangeEtaleLocalRingHom B hL hS hsq x'))
      (CommRingCat.ofHom (etaleLocalRingHom B hA hL (Kummer.pencilMap n k) (x'.map g')))
      (CommRingCat.ofHom (etaleLocalRingHom B hC hS h x'))
      (CommRingCat.ofHom (etaleLocalRingHom B hC hA g' x')) := by
  let s := zeroPoint k
  let p : ∀ a : etaleNeighborhoodAffineIndex (lineSite k) (Kummer.affLine k) (lineSite_contains k) s,
      (etaleNeighborhoodAffineDiagram (lineSite k) (Kummer.affLine k) (lineSite_contains k) s).obj a ⟶
        Kummer.affLine k :=
    fun a => (lineSite k).inclusion.map
      ((etaleNeighborhoodAffineInclusion (lineSite k) (Kummer.affLine k) (lineSite_contains k) s).obj a).1.obj.hom
  have : ∀ a, LocallyOfFiniteType (p a) := fun a => inferInstance
  have : ∀ a, LocallyQuasiFinite (p a) := fun a => (locallyQuasiFinite_of_etale (p a)).2
  exact isPushout_etaleLocalRingHom_of_limit B hA hL
    (strictHenselizationAffineConeIsLimit (lineSite k) (Kummer.affLine k) (lineSite_contains k) s)
    hS hC hsq p
    (strictHenselizationAffineCone_π_comp_hom_eq (lineSite k) (Kummer.affLine k) (lineSite_contains k) s)
    (fun {i j} a => ((lineSite k).inclusion.map_comp _ _).symm.trans (congrArg (lineSite k).inclusion.map
      ((etaleNeighborhoodAffineInclusion (lineSite k) (Kummer.affLine k) (lineSite_contains k) s).map a).1.hom.w))
    x'

open Stacks.EtaleCohomology VanishingCycles in
/-- **Milnor fibre of the chart, pushout step.** For a big site `B` containing `𝔸^{n+1}`, `𝔸¹`, `S`, `C`
and a cartesian square `C = 𝔸^{n+1} ×_{𝔸¹} S`, a geometric point `x'` of `C` over `x` (via `g'`) and a
geometric point `t'` of the strict henselization of `S` at (the image of) `x'` lying over the generic
point, the variety of vanishing cycles of `h : C → S` at `(x', t')` with coefficients `g'^* E` has the
same cohomology as the Milnor fibre of the pencil (`vanishingCyclesFibreBaseChangeIso`). -/
theorem exists_milnorChoice_iso_of_pushout [IsAlgClosed k] (B : BigEtaleSite.{u}) {n : ℕ} {C : Scheme.{u}}
    (hA : B.Contains (Kummer.affSpace n k)) (hL : B.Contains (Kummer.affLine k))
    (hS : B.Contains (baseS k)) (hC : B.Contains C)
    (g' : C ⟶ Kummer.affSpace n k) (h : C ⟶ baseS k)
    (hsq : IsPullback g' h (Kummer.pencilMap n k) (baseToLine k)) (x' : GeometricPoint C)
    {x : Fin (n + 1) → k} (hx : Set.range (x'.map g').hom = {Kummer.closedPt n x})
    (t' : GeometricPoint (strictHenselization B (baseS k) hS (x'.map h)))
    (hgen : ∀ p : t'.source, IsGenericPoint (strictHenselizationToBase B (baseS k) hS (x'.map h)
      (t'.hom p)) (Set.univ : Set (baseS k)))
    (E : smallEtaleDerivedCategory (Kummer.affSpace n k)) (i : ℤ) :
    ∃ m : Kummer.MilnorChoice n x,
      Nonempty (cohomologyGroup (vanishingCyclesFibre B hC hS h x' t')
        ((smallEtaleDerivedPullbackAb (vanishingCyclesFibreToSource B hC hS h x' t')).obj
          ((smallEtaleDerivedPullbackAb g').obj E)) i ≅
        cohomologyGroup m.fibre ((smallEtaleDerivedPullbackAb
          (vanishingCyclesFibreToSource m.B m.hX m.hS (Kummer.pencilMap n k) m.z m.t)).obj E) i) := by
  classical
  let φ := baseChangeStrictHenselizationMap B hL hS hsq x'
  have hpush := isPushout_etaleLocalRingHom_chart B hA hL hS hC g' h hsq x'
  let m : Kummer.MilnorChoice n x :=
    { B := B, hX := hA, hS := hL, T := t'.source
      η := t'.hom ≫ strictHenselizationToBase B (baseS k) hS (x'.map h) ≫ baseToLine k
      hη := ⟨t'.residueField, inferInstance, inferInstance, ⟨Iso.refl _⟩, fun p => by
        simpa using baseToLine_isGenericPoint _ (hgen p)⟩
      z := x'.map g', hz := hx, t := t'.map φ, e := Iso.refl _
      he := by
        show (t'.hom ≫ φ) ≫ _ = 𝟙 _ ≫ _
        rw [Category.assoc, baseChangeStrictHenselizationMap_comp_toBase B hL hS hsq x']
        simp }
  refine ⟨m, ⟨?_⟩⟩
  let θ := vanishingCyclesFibreBaseChangeIso B hA hL hS hC hsq t' hpush
  have hθ := vanishingCyclesFibreBaseChangeIso_hom_toStrictHenselization B hA hL hS hC hsq t' hpush
  refine cohomologyGroupPullbackComp _ _ E i ≪≫ cohomologyGroupIsoOfIsoOver θ _ _ ?_ E i
  show θ.hom ≫ (vanishingCyclesFibreToStrictHenselization B hA hL (Kummer.pencilMap n k) (x'.map g')
      (t'.map φ) ≫ strictHenselizationToBase B (Kummer.affSpace n k) hA (x'.map g')) = _
  rw [← Category.assoc, hθ]
  simp only [Category.assoc, strictHenselizationSquareMap_comp]
  rfl

open Stacks.EtaleCohomology VanishingCycles in
/-- **Change of big site and of geometric point over a point with separably closed residue field.**
Given a geometric point `t₁` of the strict henselization of `S` at `x₁.map f` (site `B₁`), there is a
morphism `φ` to the strict henselization at `x₂.map f` (site `B₂`), compatible with the structure maps,
such that the cohomology of the vanishing-cycles fibres at `(B₁, x₁, t₁)` and `(B₂, x₂, t₁.map φ)`
agree.  (`x₁, x₂` lie over the same point `p` whose residue field is separably closed.) -/
theorem exists_map_cohomology_fibre_iso {X S : Scheme.{u}} (f : X ⟶ S) (B₁ B₂ : BigEtaleSite.{u})
    (hX₁ : B₁.Contains X) (hS₁ : B₁.Contains S) (hX₂ : B₂.Contains X) (hS₂ : B₂.Contains S)
    (x₁ x₂ : GeometricPoint X) (p : X) (hx₁ : x₁.LiesOver p) (hx₂ : x₂.LiesOver p)
    (hp : IsSepClosed (X.residueField p))
    (t₁ : GeometricPoint (strictHenselization B₁ S hS₁ (x₁.map f)))
    (K : smallEtaleDerivedCategory X) (i : ℤ) :
    ∃ φ : strictHenselization B₁ S hS₁ (x₁.map f) ⟶ strictHenselization B₂ S hS₂ (x₂.map f),
      φ ≫ strictHenselizationToBase B₂ S hS₂ (x₂.map f) = strictHenselizationToBase B₁ S hS₁ (x₁.map f) ∧
      Nonempty (cohomologyGroup (vanishingCyclesFibre B₁ hX₁ hS₁ f x₁ t₁)
          ((smallEtaleDerivedPullbackAb (vanishingCyclesFibreToSource B₁ hX₁ hS₁ f x₁ t₁)).obj K) i ≅
        cohomologyGroup (vanishingCyclesFibre B₂ hX₂ hS₂ f x₂ (t₁.map φ))
          ((smallEtaleDerivedPullbackAb
            (vanishingCyclesFibreToSource B₂ hX₂ hS₂ f x₂ (t₁.map φ))).obj K) i) := by
  classical
  let sX := strictHenselizationSiteChange B₁ B₂ X hX₁ hX₂ x₁
  let sS := strictHenselizationSiteChange B₁ B₂ S hS₁ hS₂ (x₁.map f)
  haveI : IsIso sX := inferInstance
  haveI : IsIso sS := inferInstance
  let t₁' : GeometricPoint (strictHenselization B₂ S hS₂ (x₁.map f)) := t₁.map (inv sS)
  have ht₁' : t₁'.map sS = t₁ := map_map_eq_self t₁ _ _ (IsIso.inv_hom_id sS)
  obtain ⟨φX, φS, hbX, hbS, hsq⟩ := exists_strictHenselization_iso_of_sepClosed B₂ hX₂ hS₂ f x₁ x₂
    p hx₁ hx₂ hp
  let t₂ : GeometricPoint (strictHenselization B₂ S hS₂ (x₂.map f)) := t₁'.map φS.inv
  have ht₂ : t₂.map φS.hom = t₁' := map_map_eq_self t₁' _ _ φS.inv_hom_id
  refine ⟨inv sS ≫ φS.inv, ?_, ?_⟩
  · have h1 : φS.inv ≫ strictHenselizationToBase B₂ S hS₂ (x₂.map f) =
        strictHenselizationToBase B₂ S hS₂ (x₁.map f) := by
      rw [← hbS]; simp
    have h2 := strictHenselizationSiteChange_comp B₁ B₂ S hS₁ hS₂ (x₁.map f)
    rw [Category.assoc, h1, ← h2]
    simp
  · obtain ⟨e1⟩ := nonempty_cohomologyGroup_fibre_iso f B₂ B₂ hX₂ hS₂ hX₂ hS₂ x₁ x₂ t₂ t₁'
      φX.hom φS.hom hsq hbX ht₂ K i
    obtain ⟨e2⟩ := nonempty_cohomologyGroup_fibre_iso f B₁ B₂ hX₁ hS₁ hX₂ hS₂ x₁ x₁ t₁' t₁ sX sS
      (Pencil.strictHenselizationSquareMap_siteChange f x₁ B₁ B₂ hX₁ hS₁ hX₂ hS₂)
      (strictHenselizationSiteChange_comp B₁ B₂ X hX₁ hX₂ x₁) ht₁' K i
    exact ⟨e2.symm ≪≫ e1.symm⟩

open Stacks.EtaleCohomology VanishingCycles in
/-- Cohomology is functorial in isomorphisms of the coefficient complex. -/
noncomputable def cohomologyGroupIso {F : Scheme.{u}} {M M' : smallEtaleDerivedCategory F} (e : M ≅ M')
    (i : ℤ) : cohomologyGroup F M i ≅ cohomologyGroup F M' i :=
  (DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso ((smallEtaleDerivedGlobalSections F).mapIso e)

open CategoryTheory.Limits in
/-- Pullback along `e.hom ≫ u` for an isomorphism `e`: `pullback t u ≅ pullback t v` when
`v = e.hom ≫ u`, with `hom ≫ snd = snd ≫ e.inv`. -/
noncomputable def pullbackIsoOfCompIso {T P Q R : Scheme.{u}} (t : T ⟶ R) (e : P ≅ Q) (u : Q ⟶ R)
    (v : P ⟶ R) (h : v = e.hom ≫ u) : pullback t u ≅ pullback t v where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e.inv) (by
    rw [Category.assoc, h, Iso.inv_hom_id_assoc]; exact pullback.condition)
  inv := pullback.map t v t u (𝟙 _) e.hom (𝟙 _) (by simp) (by simp [h])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.inv_hom_id]
    · simp only [pullback.map, Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.inv_hom_id]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.hom_inv_id]
    · simp only [pullback.map, Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.hom_inv_id]

open CategoryTheory.Limits in
/-- Compatibility of `pullbackIsoOfCompIso` with the second projection. -/
@[reassoc (attr := simp)]
theorem pullbackIsoOfCompIso_hom_snd {T P Q R : Scheme.{u}} (t : T ⟶ R) (e : P ≅ Q) (u : Q ⟶ R)
    (v : P ⟶ R) (h : v = e.hom ≫ u) :
    (pullbackIsoOfCompIso t e u v h).hom ≫ pullback.snd t v = pullback.snd t u ≫ e.inv :=
  pullback.lift_snd _ _ _

/-- Separability descends along a bijective base field map. -/
theorem isSeparable_of_bijective_algebraMap {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    (h : Function.Bijective (algebraMap F E)) {c : K} (hc : IsSeparable E c) : IsSeparable F c := by
  have := IsSeparable.of_equiv_equiv (x := c) (RingEquiv.ofBijective _ h).symm (RingEquiv.refl K)
    (by
      ext a
      simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom,
        RingEquiv.refl_apply]
      rw [IsScalarTower.algebraMap_apply F E K]
      congr 1
      exact (RingEquiv.ofBijective _ h).apply_symm_apply a) hc
  simpa using this

set_option backward.isDefEq.respectTransparency false in
/-- The residue field map of an open immersion is bijective. -/
theorem bijective_residueFieldMap_openImmersion {C X : Scheme.{u}} (c : C ⟶ X)
    [IsOpenImmersion c] (z : C) : Function.Bijective (c.residueFieldMap z).hom := by
  refine ⟨(c.residueFieldMap z).hom.injective, ?_⟩
  intro y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := C.presheaf.stalk z) y
  haveI : LocallyRingedSpace.IsOpenImmersion c.toLRSHom := inferInstance
  haveI : IsIso (c.stalkMap z) := inferInstanceAs <| IsIso (c.toLRSHom.stalkMap z)
  obtain ⟨b, hb⟩ := ((ConcreteCategory.bijective_of_isIso (c.stalkMap z)).2) a
  refine ⟨IsLocalRing.residue _ b, ?_⟩
  have := congrArg (fun m => m.hom b) (Scheme.residue_residueFieldMap c z)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
  rw [← hb]
  exact this

set_option backward.isDefEq.respectTransparency false in
/-- The étale local ring map of an open immersion is bijective. -/
theorem bijective_etaleLocalRingHom_openImmersion (B : BigEtaleSite.{u}) {C X : Scheme.{u}}
    (hC : B.Contains C) (hX : B.Contains X) (c : C ⟶ X) [IsOpenImmersion c]
    (x' : GeometricPoint C) : Function.Bijective (etaleLocalRingHom B hC hX c x') := by
  classical
  haveI : LocallyRingedSpace.IsOpenImmersion c.toLRSHom := inferInstance
  let z : C := x'.hom (IsLocalRing.closedPoint x'.residueField)
  haveI hiso : IsIso (c.stalkMap z) := inferInstanceAs <| IsIso (c.toLRSHom.stalkMap z)
  let g := etaleLocalRingHom B hC hX c x'
  let σ := (c.stalkMap z).hom
  have hσ : Function.Bijective σ := (ConcreteCategory.bijective_of_isIso (c.stalkMap z))
  let σe := RingEquiv.ofBijective σ hσ
  have hg1 := etaleLocalRingHom_comp_fromLocalRing B hC hX c x'
  have hg2 := toGeometricField_comp_etaleLocalRingHom B hC hX c x'
  -- surjectivity on residue fields
  have hres : ∀ u : IsLocalRing.ResidueField ↥(etaleLocalRing B C hC x'),
      ∃ a : ↥(etaleLocalRing B X hX (x'.map c)),
        IsLocalRing.residue _ (g a) = u := by
    intro u
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective u
    have hw := (mem_range_etaleResidueFieldToGeometricField_iff B C hC x'
      (etaleResidueFieldToGeometricField B C hC x' (IsLocalRing.residue _ b))).1 ⟨_, rfl⟩
    have hw' : etaleResidueFieldToGeometricField B C hC x' (IsLocalRing.residue _ b) ∈
        Set.range (etaleResidueFieldToGeometricField B X hX (x'.map c)) := by
      rw [mem_range_etaleResidueFieldToGeometricField_iff]
      let KS := IsLocalRing.ResidueField
        ↥(X.presheaf.stalk ((x'.map c).hom (IsLocalRing.closedPoint (x'.map c).residueField)))
      let KX := IsLocalRing.ResidueField ↥(C.presheaf.stalk z)
      let _ : Algebra KS x'.residueField := geometricResidueAlgebra X (x'.map c)
      let _ : Algebra KS KX := (c.residueFieldMap z).hom.toAlgebra
      have _ : IsScalarTower KS KX x'.residueField :=
        IsScalarTower.of_algebraMap_eq fun r => ConcreteCategory.congr_hom
          (Scheme.descResidueField_stalkClosedPointTo_comp c x'.hom) r
      have hb : Function.Bijective (algebraMap KS KX) :=
        bijective_residueFieldMap_openImmersion c z
      exact (show IsSeparable KS (etaleResidueFieldToGeometricField B C hC x'
        (IsLocalRing.residue _ b)) from isSeparable_of_bijective_algebraMap hb
          (show IsSeparable KX _ from hw))
    obtain ⟨v, hv⟩ := hw'
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective v
    refine ⟨a, etaleResidueFieldToGeometricField_injective B C hC x' ?_⟩
    rw [etaleResidueFieldToGeometricField_residue, ← hv,
      etaleResidueFieldToGeometricField_residue]
    exact congrArg (fun m => m a) hg2
  -- algebra structures over `R = 𝒪_{X, c z}`
  let ηC := structureSheafStalkFromLocalRing B C hC x'
  let _ : Algebra
      ↥(X.presheaf.stalk ((x'.map c).hom (IsLocalRing.closedPoint (x'.map c).residueField)))
      ↥(etaleLocalRing B C hC x') := (ηC.comp σ).toAlgebra
  have hindX := StacksDraft.indEtale_iff.mp (indEtale_etaleLocalRing B X hX (x'.map c))
  have hindC : StacksDraft.IndEtale
      ↥(X.presheaf.stalk ((x'.map c).hom (IsLocalRing.closedPoint (x'.map c).residueField)))
      ↥(etaleLocalRing B C hC x') :=
    StacksDraft.indEtale_of_equiv σe.symm (RingEquiv.refl _)
      (fun a => by
        change ηC a = ηC (σ (σe.symm a))
        rw [show σ (σe.symm a) = a from σe.apply_symm_apply a])
      (indEtale_etaleLocalRing B C hC x')
  let _ : Algebra
      ↥(X.presheaf.stalk ((x'.map c).hom (IsLocalRing.closedPoint (x'.map c).residueField)))
      (IsLocalRing.ResidueField ↥(etaleLocalRing B C hC x')) :=
    ((IsLocalRing.residue ↥(etaleLocalRing B C hC x')).comp
      (algebraMap _ ↥(etaleLocalRing B C hC x'))).toAlgebra
  let p' : ↥(etaleLocalRing B C hC x') →ₐ[↥(X.presheaf.stalk ((x'.map c).hom (IsLocalRing.closedPoint (x'.map c).residueField)))] IsLocalRing.ResidueField ↥(etaleLocalRing B C hC x') :=
    { toRingHom := IsLocalRing.residue _, commutes' := fun r => rfl }
  let gA : ↥(etaleLocalRing B X hX (x'.map c)) →ₐ[↥(X.presheaf.stalk ((x'.map c).hom (IsLocalRing.closedPoint (x'.map c).residueField)))] ↥(etaleLocalRing B C hC x') :=
    { toRingHom := g, commutes' := fun r => congrArg (fun m => m r) hg1 }
  let p : ↥(etaleLocalRing B X hX (x'.map c)) →ₐ[↥(X.presheaf.stalk ((x'.map c).hom (IsLocalRing.closedPoint (x'.map c).residueField)))]
      IsLocalRing.ResidueField ↥(etaleLocalRing B C hC x') := p'.comp gA
  have hp : Function.Surjective p := hres
  have hp' : Function.Surjective p' := IsLocalRing.residue_surjective
  obtain ⟨e, he⟩ := HenselianLocalRing.existsUnique_algEquiv_of_ind_etale hindX
    (StacksDraft.indEtale_iff.mp hindC) p p' hp hp'
  have : gA = (e : _ →ₐ[↥(X.presheaf.stalk ((x'.map c).hom (IsLocalRing.closedPoint (x'.map c).residueField)))] _) := (he gA).1 rfl
  have hge : (g : _ → _) = e := congrArg (fun m : _ →ₐ[↥(X.presheaf.stalk ((x'.map c).hom (IsLocalRing.closedPoint (x'.map c).residueField)))] _ => (m : _ → _)) this
  exact hge ▸ e.bijective

open Stacks.EtaleCohomology VanishingCycles in
/-- **The strict henselization of an open subscheme**: for an open immersion `c : C ⟶ X` the map of
strict henselizations `sh C x' ⟶ sh X (x'.map c)` is an isomorphism (the étale local rings agree). -/
theorem isIso_strictHenselizationSquareMap_openImmersion (B : BigEtaleSite.{u}) {C X : Scheme.{u}}
    (hC : B.Contains C) (hX : B.Contains X) (c : C ⟶ X) [IsOpenImmersion c] (x' : GeometricPoint C) :
    IsIso (strictHenselizationSquareMap B hC hX c x') := by
  haveI : IsIso (CommRingCat.ofHom (etaleLocalRingHom B hC hX c x')) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_etaleLocalRingHom_openImmersion B hC hX c x')
  exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (etaleLocalRingHom B hC hX c x'))))

open Stacks.EtaleCohomology VanishingCycles in
/-- **Strict henselization and open immersions.** If `c : C ⟶ X` is an open immersion and `x'` a geometric
point of `C`, the variety of vanishing cycles of `f` at `(x'.map c, t)` and that of `c ≫ f` at `(x', t)`
coincide (the strict henselizations of `C` at `x'` and of `X` at `x'.map c` agree, `etaleLocalRingHom` of
an open immersion being an isomorphism), compatibly with the maps to `X`; hence the cohomology with
coefficients in `K` resp. `c^* K` agree.  (Sub-task of `isPushout_etaleLocalRingHom_of_locallyQuasiFinite`
for the cartesian square `C = C ×_X X` with `g = c` gives the isomorphism of étale local rings, then
`vanishingCyclesFibreBaseChangeIso`.) -/
theorem nonempty_cohomology_openImmersion (B : BigEtaleSite.{u}) {C X S : Scheme.{u}}
    (hC : B.Contains C) (hX : B.Contains X) (hS : B.Contains S) (c : C ⟶ X) [IsOpenImmersion c]
    (f : X ⟶ S) (x' : GeometricPoint C)
    (t : GeometricPoint (strictHenselization B S hS ((x'.map c).map f)))
    (K : smallEtaleDerivedCategory X) (i : ℤ) :
    Nonempty (cohomologyGroup (vanishingCyclesFibre B hX hS f (x'.map c) t)
        ((smallEtaleDerivedPullbackAb (vanishingCyclesFibreToSource B hX hS f (x'.map c) t)).obj K) i ≅
      cohomologyGroup (vanishingCyclesFibre B hC hS (c ≫ f) x' t)
        ((smallEtaleDerivedPullbackAb (vanishingCyclesFibreToSource B hC hS (c ≫ f) x' t)).obj
          ((smallEtaleDerivedPullbackAb c).obj K)) i) := by
  classical
  haveI : IsIso (strictHenselizationSquareMap B hC hX c x') :=
    isIso_strictHenselizationSquareMap_openImmersion B hC hX c x'
  let e := asIso (strictHenselizationSquareMap B hC hX c x')
  let φ : strictHenselization B X hX (x'.map c) ⟶ strictHenselization B S hS (x'.map (c ≫ f)) :=
    strictHenselizationSquareMap B hX hS f (x'.map c)
  let t₀ : GeometricPoint (strictHenselization B S hS (x'.map (c ≫ f))) := t
  have hcomp : strictHenselizationSquareMap B hC hS (c ≫ f) x' = e.hom ≫ φ := by
    unfold strictHenselizationSquareMap
    rw [etaleLocalRingHom_comp B hC hX hS c f x']
    exact Spec.map_comp (CommRingCat.ofHom (etaleLocalRingHom B hX hS f (x'.map c)))
      (CommRingCat.ofHom (etaleLocalRingHom B hC hX c x'))
  have h1 : e.hom ≫ strictHenselizationToBase B X hX (x'.map c) =
      strictHenselizationToBase B C hC x' ≫ c :=
    strictHenselizationSquareMap_comp B hC hX c x'
  have hsq : e.inv ≫ strictHenselizationSquareMap B hC hS (c ≫ f) x' = φ := by
    rw [hcomp, Iso.inv_hom_id_assoc]
  let θ : pullback t₀.hom φ ≅ pullback t₀.hom (strictHenselizationSquareMap B hC hS (c ≫ f) x') :=
    pullbackIsoOfCompIso t₀.hom e φ (strictHenselizationSquareMap B hC hS (c ≫ f) x') hcomp
  have hθ : θ.hom ≫ ((pullback.snd t₀.hom (strictHenselizationSquareMap B hC hS (c ≫ f) x') ≫
        strictHenselizationToBase B C hC x') ≫ c) =
      pullback.snd t₀.hom φ ≫ strictHenselizationToBase B X hX (x'.map c) := by
    rw [Category.assoc, pullbackIsoOfCompIso_hom_snd_assoc, ← h1, Iso.inv_hom_id_assoc]
  have key := (cohomologyGroupIsoOfIsoOver θ _ _ hθ K i).trans
    (cohomologyGroupPullbackComp (pullback.snd t₀.hom (strictHenselizationSquareMap B hC hS (c ≫ f) x') ≫
        strictHenselizationToBase B C hC x') c K i).symm
  exact ⟨key⟩

open Stacks.EtaleCohomology VanishingCycles in
/-- **A geometric generic point of the strict henselization of the base.** For `s` a geometric point of
`S = Spec 𝒪^{sh}_{𝔸¹,0}` over its closed point `specialPoint`, the strict henselization of `S` at `s` is
`S` itself (`S` is strictly henselian local: `strictHenselizationToBase` is an isomorphism), so the
geometric generic point `baseη` lifts to a geometric point `t` of it.  (Sub-task of.) -/
theorem exists_geometricPoint_strictHenselization_baseη (B : BigEtaleSite.{u}) (hS : B.Contains (baseS k))
    (s : GeometricPoint (baseS k)) (hs : s.LiesOver (specialPoint k (default : Spec (CommRingCat.of k)))) :
    ∃ (t : GeometricPoint (strictHenselization B (baseS k) hS s)) (e : t.source ≅ baseT k),
      t.hom ≫ strictHenselizationToBase B (baseS k) hS s = e.hom ≫ baseη k := by
  obtain ⟨h1, h2, h3⟩ := stalk_zeroPoint_dvr k
  haveI := h1
  haveI := h2
  haveI := h3
  obtain ⟨hd, -⟩ := isDomain_and_isDiscreteValuationRing_etaleLocalRing (lineSite k) (Kummer.affLine k)
    (lineSite_contains k) (zeroPoint k)
  have hsh := etaleLocalRing_strictHenselian (lineSite k) (Kummer.affLine k) (lineSite_contains k)
    (zeroPoint k)
  haveI := hsh
  have hσ : s.LiesOver (IsLocalRing.closedPoint
      ↥(etaleLocalRing (lineSite k) (Kummer.affLine k) (lineSite_contains k) (zeroPoint k))) := by
    have h : specialPoint k (default : Spec (CommRingCat.of k)) = IsLocalRing.closedPoint
        ↥(etaleLocalRing (lineSite k) (Kummer.affLine k) (lineSite_contains k) (zeroPoint k)) := by
      haveI := structureSheafStalkToGeometricField_isLocalHom (lineSite k) (Kummer.affLine k)
        (lineSite_contains k) (zeroPoint k)
      have h1 : (default : Spec (CommRingCat.of k)) = IsLocalRing.closedPoint k := Subsingleton.elim _ _
      unfold specialPoint geometricPointToStrictHenselization
      rw [h1]
      exact (IsLocalRing.isLocalHom_iff_comap_closedPoint _).mp inferInstance
    rw [← h]; exact hs
  haveI : IsIso (strictHenselizationToBase B (baseS k) hS s) :=
    isIso_strictHenselizationToBase_of_strictlyHenselian B
      ↥(etaleLocalRing (lineSite k) (Kummer.affLine k) (lineSite_contains k) (zeroPoint k)) hS s hσ
  exact ⟨(genericGeometricPoint k).map (inv (strictHenselizationToBase B (baseS k) hS s)),
    Iso.refl _, by simp [GeometricPoint.map]⟩

open Stacks.EtaleCohomology VanishingCycles in
/-- **d7(ii). Milnor fibres of the chart.** Given the chart of `exists_milnorChart`: since `S → 𝔸¹` is the
strict henselization at `0` (so the square of étale local rings is a pushout,
`AlgebraicGeometry.vanishingCyclesFibreBaseChangeIso`, `isPushout_etaleLocalRingHom_chart`) and `c` is an
open immersion (strict henselizations agree), the Milnor fibres of `famF` at the bad point and of
`pencilMap` at `badPoint h₀` coincide, compatibly with the maps to the source and hence with the pulled
back coefficients; so `H^i(F, K) ≃ Hmil`.  (Site changes via `exists_map_cohomology_fibre_iso`.) -/
theorem exists_milnorFibreData_iso_Hmil_of_chart (hk : ringChar k ≠ 2)
    {αs : Multiset k} (f : Polynomial k) {t : ℕ} (h₀ : BadSet αs f t) (i : ℤ)
    {C : Scheme.{u}} (c : C ⟶ famX k αs f t) (g' : C ⟶ Kummer.affSpace t k) [IsOpenImmersion c]
    (w : C) (hsq : IsPullback g' (c ≫ famF k αs f t) (Kummer.pencilMap t k) (baseToLine k))
    (hw₁ : c w = badPointX k αs f t h₀) (hw₂ : g' w = Kummer.closedPt t (badPoint h₀.1))
    (hK : Nonempty ((smallEtaleDerivedPullbackAb c).obj (famK k αs f t ℓ) ≅
        (smallEtaleDerivedPullbackAb g').obj (Kummer.extByZeroKummer ℓ hk (pencilNorm αs f t)))) :
    ∃ (m₀ : VanishingCycles.MilnorFibreData (f := famF k αs f t) (η := baseη k) (famι k αs f t)
      (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t)
      (badPointZ k αs f t h₀)) (m₁ : Kummer.MilnorChoice t (badPoint h₀.1)),
      Nonempty (VanishingCycles.cohomologyGroup m₀.fibre
        (VanishingCycles.MilnorFibreData.restrict (famF k αs f t) (baseη k) (famι k αs f t) m₀
          (famK k αs f t ℓ)) i ≃+
      Kummer.Hmil ℓ hk (pencilNorm αs f t) m₁ i) := by
  classical
  obtain ⟨hK⟩ := hK
  have hsmall : Small.{u} ({famX k αs f t, Kummer.affSpace t k, Kummer.affLine k, C, baseS k} :
      Set Scheme.{u}) := inferInstance
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small
    ({famX k αs f t, Kummer.affSpace t k, Kummer.affLine k, C, baseS k} : Set Scheme.{u})
  have hX : B.Contains (famX k αs f t) := hB _ (by simp)
  have hA : B.Contains (Kummer.affSpace t k) := hB _ (by simp)
  have hL : B.Contains (Kummer.affLine k) := hB _ (by simp)
  have hC : B.Contains C := hB _ (by simp)
  have hS : B.Contains (baseS k) := hB _ (by simp)
  -- the Milnor fibre data `m₀`
  let z0 : GeometricPoint (famZ k αs f t) := Kummer.geometricPointOver _ (badPointZ k αs f t h₀)
  have hz0 : Set.range z0.hom = {badPointZ k αs f t h₀} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨p, hp⟩ => hp ▸ Kummer.geometricPointOver_apply _ _ p,
      fun h => ⟨default, by rw [Kummer.geometricPointOver_apply, h]⟩⟩
  have hz0s : ((z0.map (famι k αs f t)).map (famF k αs f t)).LiesOver
      (specialPoint k (default : Spec (CommRingCat.of k))) := by
    show famF k αs f t (famι k αs f t (z0.hom default)) = _
    rw [Kummer.geometricPointOver_apply, badPointZ_fst, badPointX_map]
  obtain ⟨t0, e0, he0⟩ := exists_geometricPoint_strictHenselization_baseη
    (famSite k αs f t) (famSite_containsS k αs f t) _ hz0s
  let m0 : VanishingCycles.MilnorFibreData (f := famF k αs f t) (η := baseη k) (famι k αs f t)
      (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t)
      (badPointZ k αs f t h₀) := ⟨z0, hz0, t0, e0, he0⟩
  -- the geometric point of the chart
  let x' : GeometricPoint C := Kummer.geometricPointOver C w
  have hx'w : x'.LiesOver w := Kummer.geometricPointOver_apply C w default
  have hx1 : (m0.z.map (famι k αs f t)).LiesOver (famι k αs f t (badPointZ k αs f t h₀)) :=
    show famι k αs f t (z0.hom default) = _ by rw [Kummer.geometricPointOver_apply]
  have hx2 : (x'.map c).LiesOver (famι k αs f t (badPointZ k αs f t h₀)) :=
    show c (x'.hom default) = _ by rw [hx'w, hw₁, badPointZ_fst]
  obtain ⟨φ, hφ, ⟨e1⟩⟩ := exists_map_cohomology_fibre_iso (famF k αs f t) (famSite k αs f t) B
    (famSite_containsX k αs f t) (famSite_containsS k αs f t) hX hS (m0.z.map (famι k αs f t))
    (x'.map c) _ hx1 hx2 (isSepClosed_residueField_badPointX f h₀) m0.t (famK k αs f t ℓ) i
  let t' := m0.t.map φ
  obtain ⟨e2⟩ := nonempty_cohomology_openImmersion B hC hX hS c (famF k αs f t) x' t'
    (famK k αs f t ℓ) i
  have hgen : ∀ p : t'.source, IsGenericPoint (strictHenselizationToBase B (baseS k) hS
      (x'.map (c ≫ famF k αs f t)) (t'.hom p)) (Set.univ : Set (baseS k)) := by
    intro p
    have h1 : strictHenselizationToBase B (baseS k) hS (x'.map (c ≫ famF k αs f t)) (t'.hom p) =
        (t0.hom ≫ strictHenselizationToBase (famSite k αs f t) (baseS k) (famSite_containsS k αs f t)
          (m0.z.map (famι k αs f t)|>.map (famF k αs f t))) p := by
      rw [← hφ]
      rfl
    rw [h1, he0]
    exact baseη_isGenericPoint k _
  have hx : Set.range (x'.map g').hom = {Kummer.closedPt t (badPoint h₀.1)} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨fun ⟨p, hp⟩ => ?_, fun h => ⟨default, ?_⟩⟩
    · rw [← hp]
      show g' (x'.hom p) = _
      rw [Kummer.geometricPointOver_apply]; exact hw₂
    · show g' (x'.hom default) = y
      rw [hx'w, hw₂, h]
  obtain ⟨m1, ⟨e3⟩⟩ := exists_milnorChoice_iso_of_pushout B hA hL hS hC g' (c ≫ famF k αs f t) hsq x' hx
    t' hgen (Kummer.extByZeroKummer ℓ hk (pencilNorm αs f t)) i
  refine ⟨m0, m1, ⟨(e1 ≪≫ e2 ≪≫ cohomologyGroupIso
    ((smallEtaleDerivedPullbackAb (vanishingCyclesFibreToSource B hC hS (c ≫ famF k αs f t) x' t')).mapIso hK)
    i ≪≫ e3).addCommGroupIsoToAddEquiv⟩⟩

/-- **d7(i)–(iii).** For some `MilnorFibreData m₀` at the bad point and some `MilnorChoice m₁` of the
pencil `𝔸^{t+1} → 𝔸¹` at `badPoint h₀`, `H^i(F_x, K) ≃ Kummer.Hmil`: the affine chart `𝔸^{t+1}_S ⊂ X`
is open, `S → 𝔸¹` is the strict henselization at `0`, so the two Milnor fibres coincide, and
`K|_{chart} = pullback of extByZeroKummer (pencilNorm αs f t)`. -/
theorem exists_milnorFibreData_iso_Hmil (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ} (h₀ : BadSet αs f t) (i : ℤ) :
    ∃ (m₀ : VanishingCycles.MilnorFibreData (f := famF k αs f t) (η := baseη k) (famι k αs f t)
      (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t)
      (badPointZ k αs f t h₀)) (m₁ : Kummer.MilnorChoice t (badPoint h₀.1)),
      Nonempty (VanishingCycles.cohomologyGroup m₀.fibre
        (VanishingCycles.MilnorFibreData.restrict (famF k αs f t) (baseη k) (famι k αs f t) m₀
          (famK k αs f t ℓ)) i ≃+
      Kummer.Hmil ℓ hk (pencilNorm αs f t) m₁ i) := by
  obtain ⟨C, c, g', hc, w, hsq, hw₁, hw₂, hK⟩ := exists_milnorChart (ℓ := ℓ) hk hnd f h₀
  exact exists_milnorFibreData_iso_Hmil_of_chart (ℓ := ℓ) hk f h₀ i c g' w hsq hw₁ hw₂ hK

/-- **d7. Milnor fibre cohomology at a bad point.** For every choice `m` of Milnor fibre data at the bad
point `badPointZ h₀` of the family, `H^i(F_x, K) ≃ Kummer.Hmil` of the pencil `𝔸^{t+1} → 𝔸¹` at `badPoint h₀`. -/
theorem milnorLocal (hk : ringChar k ≠ 2) (hℓK : IsUnit (ℓ : k))
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ} (htd : t ≤ Multiset.card αs)
    (mc : ∀ h₀ : BadSet αs f t, Kummer.MilnorChoice t (badPoint h₀.1)) (h₀ : BadSet αs f t)
    (m : VanishingCycles.MilnorFibreData (f := famF k αs f t) (η := baseη k) (famι k αs f t)
      (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t)
      (badPointZ k αs f t h₀)) (i : ℤ) :
    Nonempty (VanishingCycles.cohomologyGroup m.fibre
        (VanishingCycles.MilnorFibreData.restrict (famF k αs f t) (baseη k) (famι k αs f t) m
          (famK k αs f t ℓ)) i ≃+
      Kummer.Hmil ℓ hk (pencilNorm αs f t) (mc h₀) i) := by
  obtain ⟨m₀, m₁, ⟨e₁⟩⟩ := exists_milnorFibreData_iso_Hmil (ℓ := ℓ) hk hnd f h₀ i
  obtain ⟨e₂⟩ := cohomology_milnorFibreData_indep (ℓ := ℓ) hℓK f h₀ m m₀ i
  haveI : NeZero (ℓ : k) := ⟨hℓK.ne_zero⟩
  obtain ⟨e₃⟩ := LocalModel.hmil_choice_indep (ℓ := ℓ) hk (pencilNorm αs f t) m₁ (mc h₀) i
  exact ⟨(e₂.trans e₁).trans e₃.toAddEquiv⟩

end PencilData
end LocalModel
end ChowlaDraft
