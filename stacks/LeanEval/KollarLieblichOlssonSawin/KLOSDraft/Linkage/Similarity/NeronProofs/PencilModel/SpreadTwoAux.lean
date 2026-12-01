module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSmooth

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `exists_two_codimOne_of_disconnected`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Polynomial TopologicalSpace

universe u

namespace KLOS.Lsim

/-- Every point of a closed subset of a noetherian sober `T₀` space specialises from a minimal
point (generic point of an irreducible component) of the subset. -/
theorem exists_isMinPt_specializes_graph {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [QuasiSober X] [T0Space X] {W : Set X} (hW : IsClosed W) {w : X} (hw : w ∈ W) :
    ∃ g : X, g ∈ W ∧ (∀ y ∈ W, y ⤳ g → y = g) ∧ g ⤳ w := by
  haveI : QuasiSober W := hW.isClosedEmbedding_subtypeVal.quasiSober
  let w' : W := ⟨w, hw⟩
  let c := irreducibleComponent w'
  have hirr : IsIrreducible c := isIrreducible_irreducibleComponent
  have hcl : IsClosed c := isClosed_irreducibleComponent
  have hgen := hirr.isGenericPoint_genericPoint_closure
  rw [hcl.closure_eq] at hgen
  refine ⟨(hirr.genericPoint : W).1, (hirr.genericPoint : W).2, fun y hy hyg => ?_, ?_⟩
  · have hyg' : (⟨y, hy⟩ : W) ⤳ hirr.genericPoint :=
      (Topology.IsInducing.subtypeVal.specializes_iff).1 hyg
    have hsub : c ⊆ closure ({(⟨y, hy⟩ : W)} : Set W) := by
      rw [← hgen.def]
      exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hyg'))
        isClosed_closure
    have hyc := eq_irreducibleComponent (x := w')
      (isIrreducible_singleton.closure.isPreirreducible) hsub
    have hgy : IsGenericPoint (⟨y, hy⟩ : W) c := by
      show closure _ = c
      exact hyc.symm ▸ rfl
    exact congrArg Subtype.val (hgy.eq hgen)
  · have : (hirr.genericPoint : W) ⤳ w' :=
      specializes_iff_mem_closure.2 (by rw [hgen.def]; exact mem_irreducibleComponent)
    exact (Topology.IsInducing.subtypeVal.specializes_iff).2 this

/-- A disconnected nonempty closed fibre `f⁻¹(z)` has two distinct minimal points. -/
theorem exists_two_isMinPt_of_not_connected {X Y : Scheme.{u}} (f : X ⟶ Y) [NoetherianSpace X]
    (z : Y) (hz : IsClosed ({z} : Set Y)) (hne : (f ⁻¹' {z}).Nonempty)
    (hd : ¬ ConnectedSpace (f.fiber z)) :
    ∃ w₁ w₂ : X, IsMinPt (f ⁻¹' {z}) w₁ ∧ IsMinPt (f ⁻¹' {z}) w₂ ∧ w₁ ≠ w₂ := by
  have hW : IsClosed (f ⁻¹' {z}) := hz.preimage f.continuous
  have hpre : ¬ _root_.IsPreconnected (f ⁻¹' {z}) := by
    intro h
    apply hd
    haveI : PreconnectedSpace (f ⁻¹' {z}) := isPreconnected_iff_preconnectedSpace.1 h
    have hsurj : Function.Surjective (f.fiberHomeo z).symm := (f.fiberHomeo z).symm.surjective
    haveI : PreconnectedSpace (f.fiber z) :=
      DenseRange.preconnectedSpace (f := (f.fiberHomeo z).symm) hsurj.denseRange
        (f.fiberHomeo z).symm.continuous
    obtain ⟨w, hw⟩ := hne
    exact ⟨⟨(f.fiberHomeo z).symm ⟨w, hw⟩⟩⟩
  unfold _root_.IsPreconnected at hpre
  push Not at hpre
  obtain ⟨u, v, hu, hv, hsub, ⟨a, haW, hau⟩, ⟨b, hbW, hbv⟩, hempty⟩ := hpre
  obtain ⟨g₁, hg₁W, hg₁m, hg₁a⟩ := exists_isMinPt_specializes_graph hW haW
  obtain ⟨g₂, hg₂W, hg₂m, hg₂b⟩ := exists_isMinPt_specializes_graph hW hbW
  refine ⟨g₁, g₂, ⟨hg₁W, hg₁m⟩, ⟨hg₂W, hg₂m⟩, fun h => ?_⟩
  have h1 : g₁ ∈ u := hg₁a.mem_open hu hau
  have h2 : g₂ ∈ v := hg₂b.mem_open hv hbv
  subst h
  exact Set.eq_empty_iff_forall_notMem.1 hempty g₁ ⟨hg₁W, h1, h2⟩

/-- **Krull's Hauptidealsatz for a minimal point of a closed fibre.**  Let `f : X ⟶ Spec R` with `X`
locally noetherian, `z` a prime of `R` which is the only prime containing `a ∈ R`.  If `w` is a
minimal point of `f⁻¹(z)` then `dim 𝒪_{X,w} ≤ 1`. -/
theorem ringKrullDim_stalk_le_one {X : Scheme.{u}} [IsLocallyNoetherian X] {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (z : Spec R) (a : R) (ha : ∀ y : Spec R, a ∈ (y : PrimeSpectrum R).asIdeal → y = z)
    (haz : a ∈ (z : PrimeSpectrum R).asIdeal) {w : X} (hw : IsMinPt (f ⁻¹' {z}) w) :
    ringKrullDim (X.presheaf.stalk w) ≤ 1 := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecStalk w ≫ f)
  have hap : ∀ 𝔭 : Spec (X.presheaf.stalk w), f (X.fromSpecStalk w 𝔭) = Spec.map φ 𝔭 := by
    intro 𝔭
    rw [hφ]
    rfl
  have hmem : ∀ 𝔭 : Spec (X.presheaf.stalk w), φ a ∈ (𝔭 : PrimeSpectrum _).asIdeal →
      f (X.fromSpecStalk w 𝔭) = z := by
    intro 𝔭 h𝔭
    rw [hap]
    exact ha _ h𝔭
  have hclosed : φ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk w) := by
    have h1 := hap (IsLocalRing.closedPoint (X.presheaf.stalk w))
    rw [Scheme.fromSpecStalk_closedPoint, hw.1] at h1
    have h2 : (Spec.map φ (IsLocalRing.closedPoint (X.presheaf.stalk w)) : PrimeSpectrum R).asIdeal
        = Ideal.comap φ.hom (IsLocalRing.maximalIdeal (X.presheaf.stalk w)) := rfl
    have h3 : a ∈ (Spec.map φ (IsLocalRing.closedPoint (X.presheaf.stalk w)) :
        PrimeSpectrum R).asIdeal := by
      rw [← h1]
      exact haz
    rw [h2] at h3
    exact h3
  have hmin : IsLocalRing.maximalIdeal (X.presheaf.stalk w) ∈
      (Ideal.span {φ a}).minimalPrimes := by
    refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).2 hclosed⟩, ?_⟩
    rintro q ⟨hq, hIq⟩ -
    let 𝔮 : Spec (X.presheaf.stalk w) := ⟨q, hq⟩
    have h1 : f (X.fromSpecStalk w 𝔮) = z :=
      hmem 𝔮 ((Ideal.span_singleton_le_iff_mem _).1 hIq)
    have h2 : X.fromSpecStalk w 𝔮 ⤳ w := by
      have : X.fromSpecStalk w 𝔮 ∈ Set.range (X.fromSpecStalk w) := ⟨𝔮, rfl⟩
      rw [Scheme.range_fromSpecStalk] at this
      exact this
    have h3 := hw.2 _ h1 h2
    have h4 : 𝔮 = IsLocalRing.closedPoint (X.presheaf.stalk w) :=
      (X.fromSpecStalk w).isEmbedding.injective (h3.trans Scheme.fromSpecStalk_closedPoint.symm)
    have h5 : q = IsLocalRing.maximalIdeal (X.presheaf.stalk w) := congrArg (·.asIdeal) h4
    exact h5.ge
  have := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {φ a}) _ hmin
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast this

/-- An infinite closed subset of `Spec K[X]` is everything. -/
theorem eq_univ_of_isClosed_of_infinite {K : Type u} [Field K] {Z : Set (PrimeSpectrum K[X])}
    (hZ : IsClosed Z) (hinf : Z.Infinite) : Z = Set.univ := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).1 hZ
  by_cases hI0 : I = ⊥
  · rw [hI, hI0]
    ext x
    simp [PrimeSpectrum.mem_zeroLocus]
  exfalso
  apply hinf
  have hfin : {p : PrimeSpectrum K[X] | p.asIdeal ∈ I.minimalPrimes}.Finite :=
    (I.finite_minimalPrimes_of_isNoetherianRing).preimage
      (fun a _ b _ h => PrimeSpectrum.ext h)
  refine hfin.subset fun p hp => ?_
  have hIp : I ≤ p.asIdeal := by
    rw [hI] at hp
    exact hp
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hIp
  have hqne : q ≠ ⊥ := fun h => hI0 (le_bot_iff.1 (h ▸ hq.1.2))
  have hqmax : q.IsMaximal := hq.1.1.isMaximal hqne
  have : q = p.asIdeal := hqmax.eq_of_le p.isPrime.ne_top hqp
  show p.asIdeal ∈ I.minimalPrimes
  rw [← this]
  exact hq

section Rat

variable {K : Type u} [Field K]

/-- The function `coord - u` on `𝔸¹_K` vanishes at the rational point `u`. -/
theorem eval_coord_sub_ratLine (u : K) (s : Spec (.of K)) :
    (Line K).Γevaluation ((ratLine K u).base s)
      (AffineSpace.coord (Spec (.of K)) PUnit.unit -
        (Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u)) = 0 := by
  set c₀ : Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).inv.hom u with hc₀
  have h1 := Scheme.Γevaluation_naturality_apply (ratLine K u) s
    (AffineSpace.coord (Spec (.of K)) PUnit.unit - (Line.toSpec K).appTop.hom c₀)
  have h2 : (ratLine K u).appTop.hom (AffineSpace.coord (Spec (.of K)) PUnit.unit) = c₀ := by
    rw [ratLine_appTop_coord]; simp [algebraMapΓ, hc₀]
  have h3 : (ratLine K u).appTop.hom ((Line.toSpec K).appTop.hom c₀) = c₀ := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ratLine_toSpec]
    rfl
  have h4 : (ratLine K u).appTop.hom (AffineSpace.coord (Spec (.of K)) PUnit.unit -
      (Line.toSpec K).appTop.hom c₀) = 0 := by rw [map_sub, h2, h3, sub_self]
  rw [h4, map_zero] at h1
  exact (map_eq_zero_iff _ (RingHom.injective _)).1 h1

/-- Distinct rational points of `𝔸¹_K` are distinct points. -/
theorem ratLine_base_injective (u v : K) (s s' : Spec (.of K))
    (h : (ratLine K u).base s = (ratLine K v).base s') : u = v := by
  by_contra huv
  have hu := eval_coord_sub_ratLine u s
  have hv := eval_coord_sub_ratLine v s'
  rw [← h] at hv
  set T := (Line.toSpec K).appTop.hom with hT
  have hd : (AffineSpace.coord (Spec (.of K)) PUnit.unit - T ((Scheme.ΓSpecIso (.of K)).inv.hom u)) -
      (AffineSpace.coord (Spec (.of K)) PUnit.unit - T ((Scheme.ΓSpecIso (.of K)).inv.hom v)) =
      T ((Scheme.ΓSpecIso (.of K)).inv.hom (v - u)) := by
    rw [map_sub, map_sub]; ring
  have h0 := congrArg ((Line K).Γevaluation ((ratLine K u).base s)) hd
  rw [map_sub, hu, hv, sub_zero] at h0
  have hunit : IsUnit (v - u) := (sub_ne_zero.2 (Ne.symm huv)).isUnit
  have := ((hunit.map (Scheme.ΓSpecIso (.of K)).inv.hom).map T).map
    ((Line K).Γevaluation ((ratLine K u).base s)).hom
  exact this.ne_zero h0.symm

end Rat

section Graph

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

theorem isProper_graphToLine (H : PencilHyp gS L s₀ s₁ r p V G J B) :
    IsProper (graphToLine L s₀ s₁ gS) :=
  isProper_of_isProjectiveMorphism _ (isProjectiveMorphism_graphToLine
    (isProjectiveMorphism_of_isProjectiveHom H.hS.proj) L s₀ s₁)

instance : CompactSpace (Line K) := by
  infer_instance

theorem noetherianSpace_graphZ (H : PencilHyp gS L s₀ s₁ r p V G J B) :
    NoetherianSpace (graphZ L s₀ s₁) := by
  haveI := isProper_graphToLine H
  haveI : IsLocallyNoetherian (graphZ L s₀ s₁) :=
    LocallyOfFiniteType.isLocallyNoetherian (graphToLine L s₀ s₁ gS)
  haveI : CompactSpace (graphZ L s₀ s₁) :=
    QuasiCompact.compactSpace_of_compactSpace (graphToLine L s₀ s₁ gS)
  haveI : IsNoetherian (graphZ L s₀ s₁) := {}
  infer_instance

/-- **`Γ ⟶ 𝔸¹_K` is surjective** (so every fibre is nonempty).

Proof.  `Γ ⟶ 𝔸¹_K` is proper (`isProper_graphToLine`), so its range is closed.  For the infinitely
many `u ∈ G` the member `C_u` is integral, hence nonempty, and it is the fibre of `Γ` over the
rational point `u` (`graphToLine_pullback_member`); distinct `u` give distinct points of `𝔸¹_K`
(`ratLine_base_injective`).  An infinite closed subset of `Spec K[X]` is everything
(`eq_univ_of_isClosed_of_infinite`). -/
theorem fibre_nonempty (H : PencilHyp gS L s₀ s₁ r p V G J B) (z : Line K) :
    ((graphToLine L s₀ s₁ gS) ⁻¹' {z}).Nonempty := by
  haveI := H.hS.charZero
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  haveI := isProper_graphToLine H
  have hGinf : G.Infinite := by
    have := H.hGcof.infinite_compl
    simpa using this
  haveI : Infinite G := hGinf.to_subtype
  have hex : ∀ u : G, ∃ s : Spec (.of K), (ratLine K (u : K)).base s ∈
      Set.range (graphToLine L s₀ s₁ gS).base := by
    intro u
    obtain ⟨e, -⟩ := graphToLine_pullback_member (L := L) (s₀ := s₀) (s₁ := s₁) (gS := gS) (u : K)
    haveI := (H.hG u u.2).1
    obtain ⟨m⟩ := (inferInstance : Nonempty (pencilMember L s₀ s₁ (u : K) gS))
    let pt := e.inv.base m
    refine ⟨(pullback.snd (graphToLine L s₀ s₁ gS) (ratLine K (u : K))).base pt,
      (pullback.fst (graphToLine L s₀ s₁ gS) (ratLine K (u : K))).base pt, ?_⟩
    exact congrArg (fun g => g.base pt) (pullback.condition (f := graphToLine L s₀ s₁ gS)
      (g := ratLine K (u : K)))
  choose s hs using hex
  have hinj : Function.Injective fun u : G => (ratLine K (u : K)).base (s u) := by
    intro u v h
    exact Subtype.ext (ratLine_base_injective (u : K) (v : K) (s u) (s v) h)
  have hZinf : (Set.range (graphToLine L s₀ s₁ gS).base).Infinite :=
    Set.infinite_of_injective_forall_mem hinj hs
  have hZcl : IsClosed (Set.range (graphToLine L s₀ s₁ gS).base) :=
    (graphToLine L s₀ s₁ gS).isClosedMap.isClosed_range
  have hhom : Function.Injective (lineIso K).hom.base := by
    intro a b hab
    have := congrArg (lineIso K).inv.base hab
    simpa [← Scheme.Hom.comp_apply] using this
  have hZ'cl : IsClosed ((lineIso K).hom.base '' Set.range (graphToLine L s₀ s₁ gS).base) :=
    (lineIso K).hom.isClosedEmbedding.isClosedMap _ hZcl
  have hZ'inf : ((lineIso K).hom.base '' Set.range (graphToLine L s₀ s₁ gS).base).Infinite :=
    hZinf.image hhom.injOn
  have huniv := eq_univ_of_isClosed_of_infinite
    (Z := (lineIso K).hom.base '' Set.range (graphToLine L s₀ s₁ gS).base) hZ'cl hZ'inf
  have hz : (lineIso K).hom.base z ∈
      (lineIso K).hom.base '' Set.range (graphToLine L s₀ s₁ gS).base := by
    exact (Set.ext_iff.1 huniv _).2 trivial
  obtain ⟨z', ⟨w, rfl⟩, hz'⟩ := hz
  exact ⟨w, by simpa using hhom hz'⟩


theorem isMinPt_comp_lineIso {z : Line K} {w : graphZ L s₀ s₁}
    (hw : IsMinPt ((graphToLine L s₀ s₁ gS) ⁻¹' {z}) w) :
    IsMinPt ((graphToLine L s₀ s₁ gS ≫ (lineIso K).hom) ⁻¹' {(lineIso K).hom.base z}) w := by
    have : ((graphToLine L s₀ s₁ gS ≫ (lineIso K).hom) ⁻¹' {(lineIso K).hom.base z}) =
        (graphToLine L s₀ s₁ gS) ⁻¹' {z} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' : (lineIso K).hom.base ((graphToLine L s₀ s₁ gS).base y) =
            (lineIso K).hom.base z := h
        have hinj : Function.Injective (lineIso K).hom.base := by
          intro a b hab
          have := congrArg (lineIso K).inv.base hab
          simpa [← Scheme.Hom.comp_apply] using this
        exact hinj h'
      · show (lineIso K).hom.base ((graphToLine L s₀ s₁ gS).base y) = _
        rw [h]
    rw [this]
    exact hw

theorem isLocallyNoetherian_graphZ (H : PencilHyp gS L s₀ s₁ r p V G J B) :
    IsLocallyNoetherian (graphZ L s₀ s₁) :=
  haveI := isProper_graphToLine H
  LocallyOfFiniteType.isLocallyNoetherian (graphToLine L s₀ s₁ gS)

/-- A point of `S` which is not the generic point has `coheight ≠ 0`. -/
theorem coheight_ne_zero_of_closure_ne_univ (H : PencilHyp gS L s₀ s₁ r p V G J B) {x : S}
    (hx : closure ({x} : Set S) ≠ Set.univ) : Order.coheight x ≠ 0 := by
  haveI := H.hS.irreducible
  rw [Order.coheight_ne_zero]
  intro hmax
  have h1 : x ≤ genericPoint S := genericPoint_specializes x
  have h2 : genericPoint S ≤ x := hmax h1
  apply hx
  have h3 : x ⤳ genericPoint S := h2
  have := (genericPoint_spec S).def
  have h4 := specializes_iff_closure_subset.1 h3
  rw [this] at h4
  exact Set.eq_univ_of_univ_subset h4

/-- **A minimal point of a closed fibre of `Γ ⟶ 𝔸¹_K` lies over a codimension-one point of `S`**
(given that it lies over a non-base point and not over the generic point of `S`).

`π₁` is a local isomorphism at `w` (`isIso_stalkMap_graphToS`), so `dim 𝒪_{S,π₁(w)} = dim 𝒪_{Γ,w}`,
which is `≤ 1` by Krull (`ringKrullDim_stalk_le_one`), and `≠ 0` since `π₁(w)` is not the generic
point. -/
theorem coheight_eq_one_of_isMinPt (H : PencilHyp gS L s₀ s₁ r p V G J B) (z : Line K) (P : K[X])
    (ha : ∀ y : Spec (CommRingCat.of K[X]), P ∈ (y : PrimeSpectrum K[X]).asIdeal →
      y = (lineIso K).hom.base z)
    (haz : P ∈ (((lineIso K).hom.base z : Spec (CommRingCat.of K[X])) :
      PrimeSpectrum K[X]).asIdeal)
    {w : graphZ L s₀ s₁} (hgen : closure ({(graphToS L s₀ s₁).base w} : Set S) ≠ Set.univ)
    (hw : IsMinPt ((graphToLine L s₀ s₁ gS) ⁻¹' {z}) w)
    (hb : (graphToS L s₀ s₁).base w ∉ zeroSetOf L s₀ ∩ zeroSetOf L s₁) :
    Order.coheight ((graphToS L s₀ s₁).base w) = 1 := by
  haveI := isLocallyNoetherian_graphZ H
  have hw' : IsMinPt ((graphToLine L s₀ s₁ gS ≫ (lineIso K).hom) ⁻¹' {(lineIso K).hom.base z}) w :=
    isMinPt_comp_lineIso hw
  have hle := ringKrullDim_stalk_le_one (graphToLine L s₀ s₁ gS ≫ (lineIso K).hom) _ P ha haz hw'
  have h1 : (graphToS L s₀ s₁).base w ∉ zeroSetOf L s₁ := fun h1 =>
    hb ⟨graphToS_mem_zeroSetOf_zero w h1, h1⟩
  let U : S.Opens := ⟨Stacks.Ample.nonvanishingLocus L s₁,
    Stacks.NonvanishingOpen.isOpen_nonvanishingLocus S L s₁⟩
  have hU : ∀ x ∈ U, x ∉ zeroSetOf L s₁ := fun x hx hx' => hx' hx
  haveI := isIso_stalkMap_graphToS (L := L) (s₀ := s₀) (s₁ := s₁) U hU w (by
    simpa [U, zeroSetOf] using h1)
  have heq := ringKrullDim_eq_of_ringEquiv
    (asIso ((graphToS L s₀ s₁).stalkMap w)).commRingCatIsoToRingEquiv
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight] at heq
  rw [← heq] at hle
  have h0 := coheight_ne_zero_of_closure_ne_univ H hgen
  have h2 : Order.coheight ((graphToS L s₀ s₁).base w) ≤ 1 := by exact_mod_cast hle
  exact le_antisymm h2 (ENat.one_le_iff_ne_zero.2 h0)

end Graph

end KLOS.Lsim

end
