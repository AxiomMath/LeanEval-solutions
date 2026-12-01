module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.RationalTranslate
public import Mathlib.Topology.NoetherianSpace

set_option maxSynthPendingDepth 3

/-!
# A maximal irreducible closed subset of `T` through `0`

Let `A` be an abelian variety over an algebraically closed field and `T ⊆ A` a closed subset whose
rational points form an infinite subgroup.  Then `T` contains an irreducible closed subset through
`0` with more than one point, which is maximal among irreducible subsets of `T` (this is a
topological shadow of the identity component of `T`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Poincare

variable {L : Type u} [Field L] [IsAlgClosed L] (A : Ob L) [GrpObj A] [IsAbelianVariety L A]

instance noetherianSpace_left : TopologicalSpace.NoetherianSpace A.left := by
  haveI : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  haveI : IsNoetherian A.left := {}
  infer_instance

/-- A closed subset of `A` whose rational points form a subgroup. -/
structure IsRatSubgroup (T : Set A.left) : Prop where
  isClosed : IsClosed T
  one : Set.range (1 : 𝟙_ (Ob L) ⟶ A).left ⊆ T
  mul : ∀ x y : 𝟙_ (Ob L) ⟶ A, Set.range x.left ⊆ T → Set.range y.left ⊆ T →
    Set.range (x * y).left ⊆ T
  inv : ∀ x : 𝟙_ (Ob L) ⟶ A, Set.range x.left ⊆ T → Set.range (x⁻¹).left ⊆ T

theorem exists_rat_of_closedPoint (y : A.left) (hy : IsClosed {y}) :
    ∃ g : 𝟙_ (Ob L) ⟶ A, ratPt A g = y :=
  ⟨ofSection A (pointOfClosedPoint A.hom y hy) (pointOfClosedPoint_comp A.hom y hy),
    pointOfClosedPoint_apply A.hom y hy _⟩

theorem exists_closedPoint_mem {t : Set A.left} (ht : IsClosed t) (hne : t.Nonempty) :
    ∃ y ∈ t, IsClosed ({y} : Set A.left) := by
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  obtain ⟨y, hyt, hy⟩ := nonempty_inter_closedPoints (X := A.left) (Z := t) hne
    ht.isLocallyClosed
  exact ⟨y, hyt, hy⟩

theorem translation_left_ratPt (x g : 𝟙_ (Ob L) ⟶ A) :
    (translation A g).left (ratPt A x) = ratPt A (x * g) := by
  rw [← comp_translation A x g]
  rfl

theorem translation_left_injective (g : 𝟙_ (Ob L) ⟶ A) : Function.Injective (translation A g).left := by
  have h : Function.LeftInverse (translation A g⁻¹).left (translation A g).left := fun a => by
    have := congrArg (fun f : A ⟶ A => f.left a) (translation_comp_translation A g g⁻¹)
    simpa [translation_one] using this
  exact h.injective

variable {A}

theorem IsRatSubgroup.exists_irreducible_ne_one {T : Set A.left} (hT : IsRatSubgroup A T)
    (hinf : {x : 𝟙_ (Ob L) ⟶ A | Set.range x.left ⊆ T}.Infinite) :
    ∃ D : Set A.left, IsIrreducible D ∧ D ⊆ T ∧ ratPt A 1 ∈ D ∧ ∃ d ∈ D, d ≠ ratPt A 1 := by
  by_contra hno
  have hno' : ∀ D : Set A.left, IsIrreducible D → D ⊆ T → ratPt A 1 ∈ D → ∀ d ∈ D, d = ratPt A 1 :=
    fun D hD hDT h0 d hd => by
      by_contra hne
      exact hno ⟨D, hD, hDT, h0, d, hd, hne⟩
  obtain ⟨S, hSfin, hScl, hSirr, hTS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hT.isClosed
  have hfin_t : ∀ t ∈ S, t.Finite := by
    intro t ht
    have htT : t ⊆ T := by rw [hTS]; exact Set.subset_sUnion_of_mem ht
    obtain ⟨c, hc⟩ := (hSirr t ht).nonempty
    obtain ⟨y, hyt, hy⟩ := exists_closedPoint_mem A (hScl t ht) ⟨c, hc⟩
    obtain ⟨g, hg⟩ := exists_rat_of_closedPoint A y hy
    have hgT : Set.range g.left ⊆ T := by
      rw [range_rat_left, hg]; simpa using htT hyt
    have hginv := hT.inv g hgT
    have hmaps := translation_mapsTo A T hT.isClosed hT.mul g⁻¹ hginv
    refine (Set.finite_singleton y).subset fun c hc => ?_
    have hirr := (hSirr t ht).image (translation A g⁻¹).left
      (translation A g⁻¹).left.continuous.continuousOn
    have h0 : ratPt A 1 ∈ (translation A g⁻¹).left '' t :=
      ⟨y, hyt, by rw [← hg, translation_left_ratPt]; simp⟩
    have := hno' _ hirr (by rintro _ ⟨s, hs, rfl⟩; exact hmaps s (htT hs)) h0 _ ⟨c, hc, rfl⟩
    refine translation_left_injective A g⁻¹ ?_
    rw [this]
    rw [← hg, translation_left_ratPt]; simp
  have hTfin : T.Finite := by
    rw [hTS]
    exact hSfin.sUnion hfin_t
  refine hinf ((hTfin.preimage (ratPt_injective A).injOn).subset fun x hx => ?_)
  exact hx ⟨_, rfl⟩

theorem IsRatSubgroup.exists_maximal_irreducible {T : Set A.left} (hT : IsRatSubgroup A T)
    {D : Set A.left} (hD : IsIrreducible D) (hDT : D ⊆ T) :
    ∃ C : Set A.left, IsClosed C ∧ IsIrreducible C ∧ D ⊆ C ∧ C ⊆ T ∧
      ∀ E : Set A.left, IsIrreducible E → E ⊆ T → C ⊆ E → E ⊆ C := by
  obtain ⟨S, hSfin, hScl, hSirr, hTS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hT.isClosed
  have hin : ∀ E : Set A.left, IsIrreducible E → E ⊆ T → ∃ t ∈ S, E ⊆ t := by
    intro E hE hET
    obtain ⟨z, hz, hEz⟩ := isIrreducible_iff_sUnion_isClosed.1 hE hSfin.toFinset
      (fun z hz => hScl z (hSfin.mem_toFinset.1 hz))
      (by rw [Set.Finite.coe_toFinset, ← hTS]; exact hET)
    exact ⟨z, hSfin.mem_toFinset.1 hz, hEz⟩
  obtain ⟨t0, ht0, hDt0⟩ := hin D hD hDT
  have hPfin : {t ∈ S | D ⊆ t}.Finite := hSfin.subset fun t ht => ht.1
  obtain ⟨C, ⟨hCS, hDC⟩, hmax⟩ := Set.Finite.exists_maximal hPfin ⟨t0, ht0, hDt0⟩
  refine ⟨C, hScl C hCS, hSirr C hCS, hDC, ?_, fun E hE hET hCE => ?_⟩
  · rw [hTS]; exact Set.subset_sUnion_of_mem hCS
  · obtain ⟨t', ht', hEt'⟩ := hin E hE hET
    exact hEt'.trans (hmax ⟨ht', hDC.trans (hCE.trans hEt')⟩ (hCE.trans hEt'))

end KLOS.AV.Poincare

end
