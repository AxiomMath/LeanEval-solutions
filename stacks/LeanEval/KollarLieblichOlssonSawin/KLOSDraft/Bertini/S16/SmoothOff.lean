module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Smooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Open
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Inst
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.SmoothLocus
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

set_option maxSynthPendingDepth 3

/-!
# Bertini for smoothness away from the base locus

Section 16 of the Bertini chain: for `X` proper over `k` of characteristic `0` and ample `L`, a
closed subscheme `W` and finitely many closed subschemes `Z i`, a general section of
`vanishingSections k f W L n` (for `n ≥ n₀`) cuts each `Z i` in a scheme that is smooth over `k`
at the points lying off `W`, whenever `Z i` is smooth there.

## Main results
* `KLOS.Bertini.S16.restrLin` : restriction of global sections along a morphism, as a `k`-linear
  map.
* `KLOS.Bertini.S16.exists_open_smoothLocus` : the smooth locus of a closed subscheme is the
  preimage of an open of `X`.
* `KLOS.Bertini.S16.smooth_general_at` : the statement at a fixed degree.
* `KLOS.Bertini.S16.exists_smooth_general` : the eventual-degree version.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme Stacks.ProjectiveFromSections KLOS.Bertini

universe u

namespace KLOS.Bertini.S16

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Restriction of global sections along any morphism, `k`-linear for the induced structure maps. -/
def restrLin {Y : Scheme.{u}} (g : Y ⟶ X) (F : X.Modules) :
    Stacks.Bertini.globalSections k f F →ₗ[k]
      Stacks.Bertini.globalSections k (g ≫ f) ((Scheme.Modules.pullback g).obj F) where
  toFun s := pullbackGlobalSections g F s
  map_add' s t := map_add (ConcreteCategory.hom (pullbackGlobalSections g F)) s t
  map_smul' _ s := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul g F _ s

/-- An open subset of `X` cutting out the smooth locus of a closed subscheme `Z`. -/
theorem exists_open_smoothLocus [LocallyOfFiniteType f] (Z : X.IdealSheafData) :
    ∃ O : X.Opens, Z.subschemeι ⁻¹ᵁ O = (Z.subschemeι ≫ f).smoothLocus := by
  have hind : Topology.IsInducing Z.subschemeι.base := Z.subschemeι.isEmbedding.isInducing
  obtain ⟨O, hO, hOe⟩ := hind.isOpen_iff.1 (Z.subschemeι ≫ f).smoothLocus.isOpen
  exact ⟨⟨O, hO⟩, SetLike.coe_injective hOe⟩

variable {L : X.Modules} [IsInvertibleModule X L]

theorem smooth_general_at [CharZero k] [IsProper f] (W Z : X.IdealSheafData) (n : ℤ)
    (h : GeneratesOffSupport k f W L n)
    [FiniteDimensional k (vanishingSections k f W L n)] :
    IsGeneral (k := k) (V := vanishingSections k f W L n) (fun s =>
      ∀ p : (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme,
        (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι p ∉ W.support →
        ∀ q : Z.subscheme,
          Z.subschemeι q = (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι p →
          SmoothAt (Z.subschemeι ≫ f) q →
          SmoothAt ((Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι ≫ f) p) := by
  classical
  haveI : Infinite k := CharZero.infinite k
  haveI : LocallyOfFiniteType f := inferInstance
  by_cases hV0 : Module.finrank k (vanishingSections k f W L n) = 0
  · refine isGeneral_true _ fun s => ?_
    have : Subsingleton (vanishingSections k f W L n) := Module.finrank_zero_iff.1 hV0
    obtain rfl : s = 0 := Subsingleton.elim _ _
    haveI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (tensorPowModule X L n) 1 :=
      flf_one _
    have h0 : zeroSchemeOfSection X (tensorPowModule X L n) (sec (0 : vanishingSections k f W L n))
        = ⊥ := zeroScheme_zero_eq_bot _ 1
    rw [h0, sup_bot_eq]
    intro p _ q hq hsm
    obtain rfl : q = p := Z.subschemeι.isEmbedding.injective hq
    exact hsm
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hV0
  set V := vanishingSections k f W L n with hVdef
  let b : Module.Basis (Fin (N + 1)) k V := (Module.finBasis k V).reindex (finCongr hN)
  haveI hinvM := isInvertible_of_module (tensorPowModule X L n)
  haveI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (tensorPowModule X L n) 1 :=
    flf_one _
  obtain ⟨O, hO⟩ := exists_open_smoothLocus f Z
  set U' : X.Opens := O ⊓ openOff W with hU'def
  set j : U'.toScheme ⟶ X := U'.ι with hjdef
  set f' : U'.toScheme ⟶ Spec (.of k) := j ≫ f with hf'def
  haveI : LocallyOfFiniteType f' := inferInstance
  haveI : QuasiCompact f' := by
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    haveI : QuasiCompact j := inferInstance
    exact inferInstance
  set M' : U'.toScheme.Modules := (Scheme.Modules.pullback j).obj (tensorPowModule X L n) with hM'
  haveI hinvM' : IsInvertibleModule U'.toScheme M' :=
    Stacks.Chow.GenuineChern.isInvertible_pullback j _
  let φ₀ : Stacks.Bertini.globalSections k f (tensorPowModule X L n) →ₗ[k]
      Stacks.Bertini.globalSections k f' M' := restrLin f j (tensorPowModule X L n)
  let V' : LinSys f' M' := Submodule.map φ₀ V
  haveI : FiniteDimensional k V' := inferInstance
  have hbpf : IsBaseFree V' := by
    intro x
    have hy : j.base x ∈ openComplement W := x.2.2
    obtain ⟨i, hi⟩ := exists_mem_nvCover_basisSection k f b h hy
    refine ⟨φ₀ ((b i : V) : Stacks.Bertini.globalSections k f (tensorPowModule X L n)),
      Submodule.mem_map.2 ⟨((b i : V) : Stacks.Bertini.globalSections k f (tensorPowModule X L n)),
        (b i).2, rfl⟩, ?_⟩
    show x ∉ (zeroSchemeOfSection U'.toScheme M' (pullbackGlobalSections j (tensorPowModule X L n)
      (sec (b i)))).support
    rw [SectionZeroScheme.zeroSchemeOfSection_pullback j _ 1 _]
    have hi' : j.base x ∈ Stacks.Ample.nonvanishingLocus (tensorPowModule X L n)
        (sec (b i)) := by
      have h1 : (j.base x) ∈ (nvCover (basisSection k f b) i : Set X) := hi
      have h2 := Stacks.NonvanishingOpen.coe_nonvanishingOpen X (tensorPowModule X L n)
        (basisSection k f b i)
      exact h2 ▸ h1
    have := (AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme
      (tensorPowModule X L n) _ _).1 hi'
    intro hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact this hx
  set Z' : U'.toScheme.IdealSheafData := Z.comap j with hZ'def
  have hZ' : Smooth (Z'.subschemeι ≫ f') := by
    obtain ⟨eZ, hZe⟩ := exists_iso_comap_open Z U'
    have h1 : Smooth ((Z.subschemeι ⁻¹ᵁ U').ι ≫ Z.subschemeι ≫ f) := by
      haveI : LocallyOfFiniteType ((Z.subschemeι ⁻¹ᵁ U').ι ≫ Z.subschemeι ≫ f) := inferInstance
      rw [← Scheme.Hom.smoothLocus_eq_top_iff,
        ← Scheme.Hom.preimage_smoothLocus_eq (Z.subschemeι ⁻¹ᵁ U').ι (Z.subschemeι ≫ f)]
      rw [eq_top_iff]
      rintro x -
      show (Z.subschemeι ⁻¹ᵁ U').ι x ∈ (Z.subschemeι ≫ f).smoothLocus
      rw [← hO]
      exact (inf_le_left : U' ≤ O) x.2
    have h2 : Z'.subschemeι ≫ f' = eZ.hom ≫ (Z.subschemeι ⁻¹ᵁ U').ι ≫ Z.subschemeι ≫ f := by
      rw [hf'def, ← Category.assoc, ← hZe]
      simp only [Category.assoc]
    rw [h2]
    haveI := h1
    infer_instance
  have key := bertini_smooth f' V' hbpf Z' hZ'
  let φ : V →ₗ[k] V' := φ₀.submoduleMap V
  have hφ : Function.Surjective φ := LinearMap.submoduleMap_surjective φ₀ V
  refine (isGeneral_comap_surjective φ hφ key).mono fun s hs => ?_
  have hsec : sec (φ s) = pullbackGlobalSections j (tensorPowModule X L n) (sec s) := rfl
  rw [hsec] at hs
  set D := Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s) with hD
  obtain ⟨eQ, hQ⟩ := exists_iso_comap_open D U'
  have hsup : D.comap j = Z' ⊔ zeroSchemeOfSection U'.toScheme M'
      (pullbackGlobalSections j (tensorPowModule X L n) (sec s)) := by
    rw [hD, Scheme.IdealSheafData.comap_sup, SectionZeroScheme.zeroSchemeOfSection_pullback j _ 1 (sec s)]
  obtain ⟨eC, hC⟩ := exists_iso_of_eq hsup
  have hsm : Smooth ((D.subschemeι ⁻¹ᵁ U').ι ≫ D.subschemeι ≫ f) := by
    have h1 : Smooth (eC.hom ≫ (Z' ⊔ zeroSchemeOfSection U'.toScheme M'
        (pullbackGlobalSections j (tensorPowModule X L n) (sec s))).subschemeι ≫ f') := by
      haveI := hs
      infer_instance
    rw [← Category.assoc, hC] at h1
    have h2 : (D.comap j).subschemeι ≫ f' = eQ.hom ≫ (D.subschemeι ⁻¹ᵁ U').ι ≫ D.subschemeι ≫ f := by
      rw [hf'def, ← Category.assoc, ← hQ]
      simp only [Category.assoc]
    rw [h2] at h1
    haveI := h1
    have h3 : Smooth (eQ.inv ≫ eQ.hom ≫ (D.subschemeι ⁻¹ᵁ U').ι ≫ D.subschemeι ≫ f) := by
      infer_instance
    simpa using h3
  intro p hp q hq hqs
  have hpU' : D.subschemeι p ∈ U' := by
    refine ⟨?_, hp⟩
    have hq' : q ∈ (Z.subschemeι ≫ f).smoothLocus := (smoothAt_iff_mem_smoothLocus _ q).1 hqs
    rw [← hO] at hq'
    rw [← hq]
    exact hq'
  exact ⟨D.subschemeι ⁻¹ᵁ U', hpU', hsm⟩

theorem exists_smooth_general [CharZero k] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData) {r : ℕ} (Z : Fin r → X.IdealSheafData) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      IsGeneral (k := k) (V := vanishingSections k f W L n)
        (fun s => ∀ i, ∀ p : (Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme,
          (Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι p ∉ W.support →
          ∀ q : (Z i).subscheme,
            (Z i).subschemeι q = (Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι p →
            SmoothAt ((Z i).subschemeι ≫ f) q →
            SmoothAt ((Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι ≫ f) p) := by
  obtain ⟨n₀, hn₀⟩ := exists_bound_generatesOffSupport k f W L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL)
  refine ⟨n₀, fun n hn _ => ?_⟩
  exact IsGeneral.forall_finite fun i => smooth_general_at f W (Z i) n (hn₀ n hn)

end KLOS.Bertini.S16

end
