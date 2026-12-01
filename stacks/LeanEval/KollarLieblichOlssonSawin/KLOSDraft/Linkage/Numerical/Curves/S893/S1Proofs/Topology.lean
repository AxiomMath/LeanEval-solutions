module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs

set_option maxSynthPendingDepth 3

/-!
# S1: topological facts (generic points, finiteness)
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Order TopologicalSpace
universe u
namespace KLOS.S893
variable {C : Scheme.{u}} {k : Type u} [Field k] (fC : C ⟶ Spec (.of k))
theorem noeth [IsProper fC] : NoetherianSpace C := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian fC
  have : CompactSpace C := (QuasiCompact.compactSpace_of_compactSpace fC)
  have : IsNoetherian C := ⟨⟩
  exact IsNoetherian.noetherianSpace

theorem closure_mem_irreducibleComponents {c : C} (hc : coheight c = 0) :
    closure ({c} : Set C) ∈ irreducibleComponents C := by
  rw [Order.coheight_eq_zero] at hc
  refine ⟨isIrreducible_singleton.closure, fun T hT hsub => ?_⟩
  have hg : closure {hT.genericPoint} = closure T := hT.isGenericPoint_genericPoint_closure
  have hcT : c ∈ closure T := subset_closure (hsub (subset_closure rfl))
  rw [← hg] at hcT
  have h1 : hT.genericPoint ⤳ c := specializes_iff_mem_closure.2 hcT
  have h2 : c ≤ hT.genericPoint := Scheme.le_iff_specializes.2 h1
  have h3 : hT.genericPoint ≤ c := hc h2
  have h4 : c ⤳ hT.genericPoint := Scheme.le_iff_specializes.1 h3
  have : closure {hT.genericPoint} ⊆ closure {c} := specializes_iff_closure_subset.1 h4
  exact (subset_closure.trans (hg ▸ this) : T ⊆ _) |> fun h => h

theorem finite_generic [IsProper fC] : {c : C | coheight c = 0}.Finite := by
  have := noeth fC
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := C)
  refine Set.Finite.of_finite_image (f := fun c : C => closure ({c} : Set C))
    (hfin.subset ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact closure_mem_irreducibleComponents hc
  · intro a _ b _ hab
    exact ((specializes_iff_closure_subset.2 hab.ge).antisymm
      (specializes_iff_closure_subset.2 hab.le)).eq

theorem scheme_lt_of_le_of_ne {x y : C} (h : x ≤ y) (hne : x ≠ y) : x < y :=
  lt_of_le_not_ge h fun h' => hne
    (Specializes.antisymm (Scheme.le_iff_specializes.1 h') (Scheme.le_iff_specializes.1 h)).eq

theorem exists_generic_ge (y : C) : ∃ c : C, coheight c = 0 ∧ y ≤ c := by
  have hK : IsIrreducible (irreducibleComponent y) := isIrreducible_irreducibleComponent
  have hKc : IsClosed (irreducibleComponent y) := isClosed_irreducibleComponent
  have hg : closure {hK.genericPoint} = irreducibleComponent y := by
    rw [hK.isGenericPoint_genericPoint_closure.def]; exact hKc.closure_eq
  refine ⟨hK.genericPoint, ?_, ?_⟩
  · rw [Order.coheight_eq_zero]
    intro y' hy'
    have h1 : y' ⤳ hK.genericPoint := Scheme.le_iff_specializes.1 hy'
    have hsub : irreducibleComponent y ⊆ closure {y'} := by
      rw [← hg]; exact specializes_iff_closure_subset.1 h1
    have hmax := irreducibleComponent_mem_irreducibleComponents y
    have hy'K : closure {y'} ⊆ irreducibleComponent y :=
      hmax.2 isIrreducible_singleton.closure hsub
    have : y' ∈ closure {hK.genericPoint} := by
      rw [hg]; exact hy'K (subset_closure rfl)
    exact Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 this)
  · apply Scheme.le_iff_specializes.2
    rw [specializes_iff_mem_closure, hg]
    exact mem_irreducibleComponent

theorem finite_of_no_generic [NoetherianSpace C]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    (Z : Set C) (hZ : IsClosed Z) (hnog : ∀ c ∈ Z, ¬ coheight c = 0) : Z.Finite := by
  obtain ⟨S, hSf, hSc, hSi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine Set.Finite.sUnion hSf fun t ht => ?_
  obtain ⟨g, hg⟩ : ∃ g : C, closure ({g} : Set C) = t :=
    ⟨_, by rw [(hSi t ht).isGenericPoint_genericPoint_closure.def]; exact (hSc t ht).closure_eq⟩
  refine (Set.finite_singleton g).subset fun w hw => ?_
  have hgt : g ∈ t := by rw [← hg]; exact subset_closure rfl
  by_contra hne
  have hwg : w < g := by
    refine scheme_lt_of_le_of_ne (Scheme.le_iff_specializes.2 ?_) hne
    rw [specializes_iff_mem_closure, hg]; exact hw
  obtain ⟨c, hc, hgc⟩ := exists_generic_ge g
  have hgc' : g < c := by
    refine scheme_lt_of_le_of_ne hgc fun h => hnog _ ⟨t, ht, hgt⟩ (h ▸ hc)
  have := Order.one_lt_height_iff.2 ⟨_, _, hwg, hgc'⟩
  rw [hcurve c hc] at this
  exact lt_irrefl _ this

end KLOS.S893
end
