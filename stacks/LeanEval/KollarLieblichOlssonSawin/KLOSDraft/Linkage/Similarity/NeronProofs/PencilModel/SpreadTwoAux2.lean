module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadTwoAux
import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Stalk
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityRamificationLocus.Generizations
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalCapRegularFormula
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.Induction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

set_option maxSynthPendingDepth 3

/-!
# Local dimension of `Γ` at a point over a base point
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Polynomial TopologicalSpace

universe u

namespace KLOS.Lsim

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)}

theorem rank_one_pullback_line :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (lineToBase S)).obj L) 1 := by
  have h := Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback
    (lineToBase S) L
  exact (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one _ _).1 h

/-- A surjection with kernel of finite rank `≤ 1` inside the Jacobson radical drops the Krull
dimension by at most one. -/
theorem ringKrullDim_le_add_one_of_surjective {R T : Type*} [CommRing R] [IsNoetherianRing R]
    [CommRing T]
    (φ : R →+* T) (hφ : Function.Surjective φ) (hjac : RingHom.ker φ ≤ Ring.jacobson R)
    (hsp : (RingHom.ker φ).spanFinrank ≤ 1) : ringKrullDim R ≤ ringKrullDim T + 1 := by
  have h1 := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank (RingHom.ker φ) hjac
  have h2 : ringKrullDim (R ⧸ RingHom.ker φ) = ringKrullDim T :=
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)
  rw [h2] at h1
  refine h1.trans ?_
  gcongr
  exact_mod_cast hsp

/-- Dimension drop along the zero scheme of the section `s₀ + t s₁`: the local ring of `𝔸¹_S` at the
image of `w ∈ Γ` has dimension at most one more than the local ring of `Γ` at `w`. -/
theorem ringKrullDim_stalk_ambient_le [IsLocallyNoetherian S] (w : graphZ L s₀ s₁) :
    ringKrullDim ((𝔸(PUnit.{u+1}; S)).presheaf.stalk ((graphι L s₀ s₁).base w)) ≤
      ringKrullDim ((graphZ L s₀ s₁).presheaf.stalk w) + 1 := by
  haveI := rank_one_pullback_line (S := S) (L := L)
  haveI : IsLocallyNoetherian 𝔸(PUnit.{u+1}; S) :=
    LocallyOfFiniteType.isLocallyNoetherian (lineToBase S)
  obtain ⟨g, hg⟩ := Stacks.Chow.SectionZeroScheme.exists_stalk_eq_span
    ((Scheme.Modules.pullback (lineToBase S)).obj L) 1 (graphSec L s₀ s₁) ((graphι L s₀ s₁).base w)
  have hker := Stacks.Chow.ker_stalkMap_subschemeι_eq_stalk
    (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)) w
  have hsurj := (graphι L s₀ s₁).stalkMap_surjective w
  refine ringKrullDim_le_add_one_of_surjective ((graphι L s₀ s₁).stalkMap w).hom hsurj ?_ ?_
  · intro a ha
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    by_contra hna
    have hu : IsUnit a := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hna
    have : IsUnit (((graphι L s₀ s₁).stalkMap w).hom a) := hu.map _
    rw [RingHom.mem_ker.1 ha] at this
    exact not_isUnit_zero this
  · rw [hker, hg]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range g)).trans ?_
    have : (Set.range g).Subsingleton := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [Subsingleton.elim a b]
    exact Set.ncard_le_one_iff_subsingleton.2 this

/-- A closed point of the 2-dimensional variety `S` has local dimension `2`. -/
theorem ringKrullDim_stalk_closedPoint (hS : NPVar S K gS) (hdim : topologicalKrullDim S = 2)
    {x : S} (hx : IsClosed ({x} : Set S)) : ringKrullDim (S.presheaf.stalk x) = 2 := by
  haveI := hS.irreducible
  haveI : LocallyOfFiniteType gS := (hS.isProper).toLocallyOfFiniteType
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible K S gS x
  have h2 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk K S gS x
  have h3 := KLOS.Chow.N2.dim_closure_singleton gS x
  rw [hx.closure_eq] at h3
  have h0 : topologicalKrullDim ({x} : Set S) ≤ 0 := by
    haveI : Subsingleton ({x} : Set S) := Set.subsingleton_singleton.coe_sort
    haveI : DiscreteTopology ({x} : Set S) := Subsingleton.discreteTopology
    exact topologicalKrullDim_zero_of_discreteTopology _
  have h4 : KLOS.Chow.N2.trdegAt gS x = 0 := by
    have : (KLOS.Chow.N2.trdegAt gS x : WithBot ℕ∞) ≤ 0 := h3 ▸ h0
    have h5 : KLOS.Chow.N2.trdegAt gS x ≤ 0 := by exact_mod_cast this
    exact nonpos_iff_eq_zero.1 h5
  rw [hdim, h2] at h1
  have h6 : ((KLOS.Chow.N2.trdegAt gS x : ℕ∞) : WithBot ℕ∞) = 0 := by rw [h4]; rfl
  change (2 : WithBot ℕ∞) = ((KLOS.Chow.N2.trdegAt gS x : ℕ∞) : WithBot ℕ∞) +
    ringKrullDim (S.presheaf.stalk x) at h1
  rw [h6, zero_add] at h1
  exact h1.symm

theorem flat_affineSpace_map : Flat (AffineSpace.map PUnit.{u+1} gS) := by
  have hpb := AffineSpace.isPullback_map (n := PUnit.{u+1}) gS
  have : Flat gS := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hpb.flip this

theorem flat_fiberι_comp (z : Line K) :
    Flat ((AffineSpace.map PUnit.{u+1} gS).fiberι z ≫ lineToBase S) := by
  have h1 : IsPullback ((AffineSpace.map PUnit.{u+1} gS).fiberι z)
      (pullback.snd (AffineSpace.map PUnit.{u+1} gS) ((Line K).fromSpecResidueField z))
      (AffineSpace.map PUnit.{u+1} gS) ((Line K).fromSpecResidueField z) :=
    IsPullback.of_hasPullback _ _
  have h2 := (AffineSpace.isPullback_map (n := PUnit.{u+1}) gS).flip
  have h3 := h1.paste_horiz h2
  have : Flat ((Line K).fromSpecResidueField z ≫ Line.toSpec K) := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) h3.flip this

theorem one_le_ringKrullDim_stalk_line {z : Line K} (hz : IsClosed ({z} : Set (Line K))) :
    1 ≤ ringKrullDim ((Line K).presheaf.stalk z) := by
  haveI : IrreducibleSpace (Line K) := inferInstance
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
  have h0 : Order.coheight z ≠ 0 := by
    rw [Order.coheight_ne_zero]
    intro hmax
    have h1 : z ≤ genericPoint (Line K) := genericPoint_specializes z
    have h2 : genericPoint (Line K) ≤ z := hmax h1
    have h3 : z ⤳ genericPoint (Line K) := h2
    have h4 : genericPoint (Line K) = z := by
      have := h3.mem_closure
      rw [hz.closure_eq] at this
      exact this
    -- then `Line K` has a single point, contradicting two distinct rational points
    obtain ⟨s⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
    have e : ∀ y : Line K, y = z := fun y => by
      have h5 : y ∈ closure ({genericPoint (Line K)} : Set (Line K)) := by
        rw [(genericPoint_spec (Line K)).def]; trivial
      rw [h4, hz.closure_eq] at h5
      exact h5
    have := ratLine_base_injective (0 : K) 1 s s (by rw [e ((ratLine K 0).base s), e ((ratLine K 1).base s)])
    exact zero_ne_one this
  have : (1 : ℕ∞) ≤ Order.coheight z := ENat.one_le_iff_ne_zero.2 h0
  exact_mod_cast this

variable {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- The local ring of `𝔸¹_S` at a point over a base point and over a closed point of `𝔸¹_K`
has dimension at least `3`. -/
theorem three_le_ringKrullDim_stalk_ambient (H : PencilHyp gS L s₀ s₁ r p V G J B) (z : Line K)
    (hz : IsClosed ({z} : Set (Line K))) {w : graphZ L s₀ s₁}
    (hwz : (graphToLine L s₀ s₁ gS).base w = z)
    (hb : (graphToS L s₀ s₁).base w ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁) :
    3 ≤ ringKrullDim ((𝔸(PUnit.{u+1}; S)).presheaf.stalk ((graphι L s₀ s₁).base w)) := by
  haveI : IsLocallyNoetherian S := H.isLocallyNoetherian
  haveI : IsLocallyNoetherian 𝔸(PUnit.{u+1}; S) :=
    LocallyOfFiniteType.isLocallyNoetherian (lineToBase S)
  haveI := flat_affineSpace_map (gS := gS)
  set ŵ := (graphι L s₀ s₁).base w with hŵ
  have hq : (AffineSpace.map PUnit.{u+1} gS).base ŵ = z := hwz
  have hz' : IsClosed ({(AffineSpace.map PUnit.{u+1} gS).base ŵ} : Set (Line K)) := by
    rw [hq]; exact hz
  have hform := ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat
    (AffineSpace.map PUnit.{u+1} gS) ŵ
  have h1 := one_le_ringKrullDim_stalk_line hz'
  haveI := flat_fiberι_comp (gS := gS) ((AffineSpace.map PUnit.{u+1} gS).base ŵ)
  have h2 := ringKrullDim_stalk_le_of_flat
    ((AffineSpace.map PUnit.{u+1} gS).fiberι ((AffineSpace.map PUnit.{u+1} gS).base ŵ) ≫
      lineToBase S) ((AffineSpace.map PUnit.{u+1} gS).asFiber ŵ)
  have hx : ((AffineSpace.map PUnit.{u+1} gS).fiberι ((AffineSpace.map PUnit.{u+1} gS).base ŵ) ≫
      lineToBase S).base ((AffineSpace.map PUnit.{u+1} gS).asFiber ŵ) =
        (graphToS L s₀ s₁).base w := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.fiberι_asFiber]
    rfl
  have hxclosed : IsClosed ({(graphToS L s₀ s₁).base w} : Set S) := by
    rw [H.hbase] at hb
    obtain ⟨i, hi⟩ := hb
    exact hi ▸ H.hpc i
  have h3 := ringKrullDim_stalk_closedPoint H.hS H.hdim hxclosed
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight] at h2 h3
  rw [hx] at h2
  rw [h3] at h2
  rw [hform]
  calc (3 : WithBot ℕ∞) = 1 + 2 := by norm_num
    _ ≤ _ := add_le_add h1 h2

/-- **A point of `Γ` over a base point and over a closed point of `𝔸¹_K` has local dimension `≥ 2`.**

Math.  Let `x = π₁(w)`, a closed point of the 2-dimensional `S`, so `dim 𝒪_{S,x} = 2`.  The ambient
`𝔸¹_S ⟶ S` is flat, so for the point `ŵ` of `𝔸¹_S` underlying `w`,
`dim 𝒪_{𝔸¹_S,ŵ} = dim 𝒪_{S,x} + dim 𝒪_{fibre,ŵ} = 2 + 1 = 3`
(`ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat`; the fibre over `x` is the line
`𝔸¹_{κ(x)}` and `ŵ` lies over a closed point of `𝔸¹_K`, so it is not the generic point of that
line).  Finally `𝒪_{Γ,w} = 𝒪_{𝔸¹_S,ŵ}/(s₀ + t s₁)` (zero scheme of one section), so
`dim 𝒪_{Γ,w} ≥ 3 - 1 = 2`
(`ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank`). -/
theorem two_le_ringKrullDim_stalk_of_base (H : PencilHyp gS L s₀ s₁ r p V G J B) (z : Line K)
    (hz : IsClosed ({z} : Set (Line K))) {w : graphZ L s₀ s₁}
    (hwz : (graphToLine L s₀ s₁ gS).base w = z)
    (hb : (graphToS L s₀ s₁).base w ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁) :
    2 ≤ ringKrullDim ((graphZ L s₀ s₁).presheaf.stalk w) := by
  haveI : IsLocallyNoetherian S := H.isLocallyNoetherian
  have hA := ringKrullDim_stalk_ambient_le (S := S) (L := L) (s₀ := s₀) (s₁ := s₁) w
  have hB := three_le_ringKrullDim_stalk_ambient H z hz hwz hb
  have h := hB.trans hA
  generalize ringKrullDim ((graphZ L s₀ s₁).presheaf.stalk w) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      have h1 : ((3 : ℕ∞) : WithBot ℕ∞) ≤ (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := h
      have h2 : (3 : ℕ∞) ≤ (n : ℕ∞) + 1 := WithBot.coe_le_coe.1 h1
      have h3 : 3 ≤ n + 1 := by exact_mod_cast h2
      exact WithBot.coe_le_coe.2 (by exact_mod_cast (show 2 ≤ n by omega))



/-- **A minimal point of a closed fibre of `Γ ⟶ 𝔸¹_K` does not lie over a base point of `S`.**
(By Krull, `dim 𝒪_{Γ,w} ≤ 1`, whereas over a base point it is `≥ 2`.) -/
theorem notMem_base_of_isMinPt (H : PencilHyp gS L s₀ s₁ r p V G J B) (z : Line K) (P : K[X])
    (ha : ∀ y : Spec (CommRingCat.of K[X]), P ∈ (y : PrimeSpectrum K[X]).asIdeal →
      y = (lineIso K).hom.base z)
    (haz : P ∈ (((lineIso K).hom.base z : Spec (CommRingCat.of K[X])) :
      PrimeSpectrum K[X]).asIdeal)
    (hz : IsClosed ({z} : Set (Line K)))
    {w : graphZ L s₀ s₁} (hw : IsMinPt ((graphToLine L s₀ s₁ gS) ⁻¹' {z}) w) :
    (graphToS L s₀ s₁).base w ∉ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := by
  intro hb
  haveI := isLocallyNoetherian_graphZ H
  have hw' : IsMinPt ((graphToLine L s₀ s₁ gS ≫ (lineIso K).hom) ⁻¹' {(lineIso K).hom.base z}) w :=
    isMinPt_comp_lineIso hw
  have hle := ringKrullDim_stalk_le_one (graphToLine L s₀ s₁ gS ≫ (lineIso K).hom) _ P ha haz hw'
  have h2 := two_le_ringKrullDim_stalk_of_base H z hz hw.1 hb
  have := h2.trans hle
  norm_num at this


end

end KLOS.Lsim

end
