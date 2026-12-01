module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleCofinality
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleConnectedObjects
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GeometricFibreDegree
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorRepresentableAmbientRankOne
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EnoughGeometricPoints

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# A disconnected double cover of a connected scheme has a section

If `π : Y ⟶ U` is finite étale of constant degree `2` and `S` is connected, then every
`s : S ⟶ U` such that `S ×_U Y` is not connected lifts to `Y`.  The proof compares geometric
fibres: a proper nonempty clopen `Z ⊆ S ×_U Y` and its complement are finite étale covers of `S`
with nonempty fibres adding up to `2`, so each has degree one and maps isomorphically to `S`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace ChowlaDraft

/-- The fibre of a clopen piece of a finite étale cover at a geometric point: the fibre of the
whole cover is the disjoint union of the fibres of the two pieces. -/
theorem bijective_fiber_sum_of_isClopen {S : Scheme.{u}} (x : GeometricPoint S)
    (Yo : FiniteEtaleOver S) (s0 : Set Yo.left) (hs : IsClopen s0)
    (A1 A2 : FiniteEtaleOver S)
    (f1 : A1 ⟶ Yo) (f2 : A2 ⟶ Yo) [IsOpenImmersion f1.left] [IsOpenImmersion f2.left]
    (h1 : Set.range f1.left.base = s0) (h2 : Set.range f2.left.base = s0ᶜ) :
    Function.Bijective (Sum.elim (fun a : (finiteEtaleFiberFunctor x).obj A1 =>
        (finiteEtaleFiberFunctor x).map f1 a)
      (fun a : (finiteEtaleFiberFunctor x).obj A2 => (finiteEtaleFiberFunctor x).map f2 a)) := by
  have hmono1 : ∀ a b : (finiteEtaleFiberFunctor x).obj A1,
      (finiteEtaleFiberFunctor x).map f1 a = (finiteEtaleFiberFunctor x).map f1 b → a = b := by
    intro a b h
    exact Subtype.ext ((cancel_mono f1.left).1 (congrArg Subtype.val h))
  have hmono2 : ∀ a b : (finiteEtaleFiberFunctor x).obj A2,
      (finiteEtaleFiberFunctor x).map f2 a = (finiteEtaleFiberFunctor x).map f2 b → a = b := by
    intro a b h
    exact Subtype.ext ((cancel_mono f2.left).1 (congrArg Subtype.val h))
  have hpt : ∀ (a : (finiteEtaleFiberFunctor x).obj A1) (b : (finiteEtaleFiberFunctor x).obj A2),
      (finiteEtaleFiberFunctor x).map f1 a ≠ (finiteEtaleFiberFunctor x).map f2 b := by
    intro a b h
    have h' : a.1 ≫ f1.left = b.1 ≫ f2.left := congrArg Subtype.val h
    have e1 : (a.1 ≫ f1.left).base (default : x.source) ∈ s0 := by
      rw [← h1]; exact ⟨a.1.base default, rfl⟩
    have e2 : (b.1 ≫ f2.left).base (default : x.source) ∈ s0ᶜ := by
      rw [← h2]; exact ⟨b.1.base default, rfl⟩
    rw [← h'] at e2
    exact e2 e1
  constructor
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (hmono1 a b h)
    · exact (hpt a b h).elim
    · exact (hpt b a h.symm).elim
    · exact congrArg Sum.inr (hmono2 a b h)
  · intro τ
    have hpre : IsClopen ((τ.1.base : x.source → Yo.left) ⁻¹' s0) :=
      hs.preimage τ.1.base.hom.continuous
    rcases isClopen_iff.mp hpre with h | h
    · have hr : Set.range τ.1.base ⊆ Set.range f2.left.base := by
        rw [h2]
        rintro _ ⟨z, rfl⟩
        have : z ∉ ((τ.1.base : x.source → Yo.left) ⁻¹' s0) := by rw [h]; simp
        exact this
      refine ⟨Sum.inr ⟨IsOpenImmersion.lift f2.left τ.1 hr, ?_⟩, ?_⟩
      · rw [← MorphismProperty.Over.w f2, ← Category.assoc, IsOpenImmersion.lift_fac]; exact τ.2
      · exact Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
    · have hr : Set.range τ.1.base ⊆ Set.range f1.left.base := by
        rw [h1]
        rintro _ ⟨z, rfl⟩
        have : z ∈ ((τ.1.base : x.source → Yo.left) ⁻¹' s0) := by rw [h]; simp
        exact this
      refine ⟨Sum.inl ⟨IsOpenImmersion.lift f1.left τ.1 hr, ?_⟩, ?_⟩
      · rw [← MorphismProperty.Over.w f1, ← Category.assoc, IsOpenImmersion.lift_fac]; exact τ.2
      · exact Subtype.ext (IsOpenImmersion.lift_fac _ _ _)

/-- Uniqueness of the rank of a finite flat morphism with nonempty target. -/
theorem rank_unique_of_nonempty {X S : Scheme.{u}} [Nonempty S] (f : X ⟶ S) [IsFinite f] [Flat f]
    {r r' : ℕ} (h : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f r)
    (h' : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f r') : r = r' := by
  have a := (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq f r).mp h
    (Classical.arbitrary S)
  have b := (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq f r').mp h'
    (Classical.arbitrary S)
  exact a.symm.trans b

/-- A clopen subset of a finite étale cover, as a finite étale cover. -/
def finiteEtaleOverOfClopen {S : Scheme.{u}} (Yo : FiniteEtaleOver S) (s0 : Set Yo.left)
    (hs : IsClopen s0) : FiniteEtaleOver S :=
  letI U : Yo.left.Opens := ⟨s0, hs.isOpen⟩
  haveI : IsClosedImmersion U.ι :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι]; exact hs.isClosed)
  haveI := Yo.prop.1
  haveI := Yo.prop.2
  MorphismProperty.Over.mk ⊤ (U.ι ≫ Yo.hom) ⟨inferInstance, inferInstance⟩

/-- **A disconnected finite étale double cover of a connected scheme has a section.** -/
theorem exists_section_of_not_connectedSpace_pullback_of_rank_two {Y U S : Scheme.{u}}
    (π : Y ⟶ U) [IsFinite π] [Etale π] (hπ : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2)
    [ConnectedSpace S] (s : S ⟶ U) (hc : ¬ ConnectedSpace ↥(pullback s π)) :
    ∃ t : S ⟶ Y, t ≫ π = s := by
  classical
  haveI : Nonempty S := inferInstance
  let p : pullback s π ⟶ S := pullback.fst s π
  let Yo : FiniteEtaleOver S := MorphismProperty.Over.mk ⊤ p ⟨inferInstance, inferInstance⟩
  let x : GeometricPoint S := GeometricPoint.ofPoint S (Classical.arbitrary S)
  have hrank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank p 2 :=
    haveI := hπ
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
      (IsPullback.of_hasPullback s π).flip
  have hY : Nat.card ((finiteEtaleFiberFunctor x).obj Yo) = 2 := by
    haveI : IsFinite Yo.hom := Yo.prop.1
    haveI : Etale Yo.hom := Yo.prop.2
    exact rank_unique_of_nonempty (S := S) p
      (isFiniteLocallyFreeOfRank_natCard_finiteEtaleFiber x Yo) hrank
  haveI : Finite ((finiteEtaleFiberFunctor x).obj Yo) :=
    Nat.finite_of_card_ne_zero (by rw [hY]; norm_num)
  obtain ⟨σ0⟩ : Nonempty ((finiteEtaleFiberFunctor x).obj Yo) :=
    Nat.card_pos_iff.1 (by rw [hY]; norm_num) |>.1
  haveI : Nonempty ↥(pullback s π) := ⟨σ0.1.base default⟩
  obtain ⟨s0, hs, hne, hnu⟩ : ∃ s0 : Set ↥(pullback s π), IsClopen s0 ∧ s0.Nonempty ∧ s0 ≠ Set.univ := by
    by_contra hno
    push Not at hno
    exact hc (connectedSpace_iff_clopen.2 ⟨inferInstance, fun s0 h => by
      by_cases h0 : s0 = ∅
      · exact Or.inl h0
      · exact Or.inr (hno s0 h (Set.nonempty_iff_ne_empty.2 h0))⟩)
  let A1 : FiniteEtaleOver S := finiteEtaleOverOfClopen Yo s0 hs
  let A2 : FiniteEtaleOver S := finiteEtaleOverOfClopen Yo s0ᶜ hs.compl
  let f1 : A1 ⟶ Yo := MorphismProperty.Over.homMk (Scheme.Opens.ι ⟨s0, hs.isOpen⟩) rfl
  let f2 : A2 ⟶ Yo := MorphismProperty.Over.homMk (Scheme.Opens.ι ⟨s0ᶜ, hs.compl.isOpen⟩) rfl
  haveI : IsOpenImmersion f1.left :=
    inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι (⟨s0, hs.isOpen⟩ : Yo.left.Opens)))
  haveI : IsOpenImmersion f2.left :=
    inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι (⟨s0ᶜ, hs.compl.isOpen⟩ : Yo.left.Opens)))
  have hbij := bijective_fiber_sum_of_isClopen x Yo s0 hs A1 A2 f1 f2
    (Scheme.Opens.range_ι (⟨s0, hs.isOpen⟩ : Yo.left.Opens))
    (Scheme.Opens.range_ι (⟨s0ᶜ, hs.compl.isOpen⟩ : Yo.left.Opens))
  haveI : ConnectedSpace S := inferInstance
  haveI : Nonempty A1.left := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨(⟨y, hy⟩ : (⟨s0, hs.isOpen⟩ : Yo.left.Opens))⟩
  haveI : Nonempty A2.left := by
    obtain ⟨y, hy⟩ := Set.ne_univ_iff_exists_notMem _ |>.1 hnu
    exact ⟨(⟨y, hy⟩ : (⟨s0ᶜ, hs.compl.isOpen⟩ : Yo.left.Opens))⟩
  obtain ⟨a1⟩ := nonempty_finiteEtaleFiber_of_nonempty_left x A1
  obtain ⟨a2⟩ := nonempty_finiteEtaleFiber_of_nonempty_left x A2
  haveI : Finite (((finiteEtaleFiberFunctor x).obj A1) ⊕ ((finiteEtaleFiberFunctor x).obj A2)) :=
    Finite.of_injective _ hbij.1
  have hcard : Nat.card ((finiteEtaleFiberFunctor x).obj A1) +
      Nat.card ((finiteEtaleFiberFunctor x).obj A2) = 2 := by
    rw [← hY, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.ofBijective _ hbij)
  haveI : Finite ((finiteEtaleFiberFunctor x).obj A1) :=
    Finite.of_injective (Sum.inl : _ → _ ⊕ ((finiteEtaleFiberFunctor x).obj A2)) Sum.inl_injective
  haveI : Finite ((finiteEtaleFiberFunctor x).obj A2) :=
    Finite.of_injective (Sum.inr : _ → ((finiteEtaleFiberFunctor x).obj A1) ⊕ _) Sum.inr_injective
  have c1 : 0 < Nat.card ((finiteEtaleFiberFunctor x).obj A1) :=
    Nat.card_pos_iff.2 ⟨⟨a1⟩, inferInstance⟩
  have c2 : 0 < Nat.card ((finiteEtaleFiberFunctor x).obj A2) :=
    Nat.card_pos_iff.2 ⟨⟨a2⟩, inferInstance⟩
  have hone : Nat.card ((finiteEtaleFiberFunctor x).obj A1) = 1 := by omega
  haveI : IsIso A1.hom := by
    have := isFiniteLocallyFreeOfRank_natCard_finiteEtaleFiber x A1
    rw [hone] at this
    exact Stacks.Morphisms.isIso_of_isFiniteLocallyFreeOfRank_one _ this
  let g : Yo.left ⟶ Y := pullback.snd s π
  have hcond : g ≫ π = Yo.hom ≫ s := (pullback.condition (f := s) (g := π)).symm
  refine ⟨inv A1.hom ≫ f1.left ≫ g, ?_⟩
  have hw : f1.left ≫ Yo.hom = A1.hom := MorphismProperty.Over.w f1
  rw [Category.assoc, Category.assoc, hcond, ← Category.assoc f1.left, hw]
  simp

end ChowlaDraft
