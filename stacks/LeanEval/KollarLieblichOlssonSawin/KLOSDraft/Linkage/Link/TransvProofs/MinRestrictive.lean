module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Residue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Basic

set_option maxSynthPendingDepth 3

/-!
# Scheme-theoretic helper lemmas for `minRestrictive_iff_reduced` (book 8.8.3)

* `exists_lift_of_reduced`: a morphism from a reduced scheme whose range lies in the range of a
  closed immersion factors through it;
* `isReduced_of_factor`: if the closed immersion `j : S ⟶ X` factors through the reduced closed
  subscheme `redSub P` and has image `P`, then `S` is reduced;
* `finite_closed_of_dim_zero`: a closed subset of dimension `0` of a Noetherian space is finite
  and consists of closed points.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Opposite
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.TransvProofs

variable {X : Scheme.{u}}

open TopologicalSpace

/-- The second projection `Z ∩ W ⟶ redSub W`. -/
def interSnd (Z W : Set X) : interSch Z W ⟶ redSub W := Limits.pullback.snd (redSubι Z) (redSubι W)

theorem interSnd_comp (Z W : Set X) : interSnd Z W ≫ redSubι W = ιT Z W :=
  snd_comp_eq Z W

theorem exists_lift_of_reduced {Y Z T : Scheme.{u}} [IsReduced Y] (i : T ⟶ Z)
    [IsClosedImmersion i] (g : Y ⟶ Z) (h : Set.range g ⊆ Set.range i) :
    ∃ l : Y ⟶ T, l ≫ i = g := by
  have hs : Surjective (Limits.pullback.fst g i) := by
    refine ⟨fun y => ?_⟩
    have : y ∈ Set.range (Limits.pullback.fst g i) := by
      rw [Scheme.Pullback.range_fst]
      exact h ⟨y, rfl⟩
    exact this
  haveI : IsIso (Limits.pullback.fst g i) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (Limits.pullback.fst g i) ≫ Limits.pullback.snd g i, by
    rw [Category.assoc, ← Limits.pullback.condition]; simp⟩


theorem isReduced_of_factor {S : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j] (P : Set X)
    (hP : IsClosed P) (hr : Set.range j = P) (g : S ⟶ redSub P) (hg : g ≫ redSubι P = j) :
    IsReduced S := by
  haveI : IsReduced (redSub P) := by unfold redSub redIdeal; infer_instance
  haveI : IsClosedImmersion g := by
    have : IsClosedImmersion (g ≫ redSubι P) := hg ▸ inferInstance
    exact IsClosedImmersion.of_comp_isClosedImmersion g (redSubι P)
  haveI : Surjective g := by
    refine ⟨fun y => ?_⟩
    have hy : redSubι P y ∈ Set.range j := by
      have h2 : redSubι P y ∈ Set.range (redSubι P) := Set.mem_range_self y
      rw [LP.range_redSubι hP] at h2; rw [hr]; exact h2
    obtain ⟨s, hs⟩ := hy
    refine ⟨s, ?_⟩
    apply (redSubι P).isEmbedding.injective
    rw [← hs, ← hg]; rfl
  haveI : IsIso g := isIso_of_isClosedImmersion_of_surjective g
  exact isReduced_of_isOpenImmersion g


theorem pt_closed_of_dim_zero {P : Set X}
    (hd : topologicalKrullDim P = (0 : ℕ)) (x : P) : IsClosed ({x} : Set P) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  by_contra hne
  have hyx : y ≠ x := fun h => hne (by simp [h])
  have hle : closure ({y} : Set P) ≤ closure {x} :=
    closure_minimal (Set.singleton_subset_iff.2 hy) isClosed_closure
  have hlt : closure ({y} : Set P) < closure {x} := by
    refine lt_of_le_of_ne hle fun h => hyx ?_
    have : Inseparable y x := by
      rw [inseparable_iff_closure_eq, h]
    exact this.eq
  let a : IrreducibleCloseds P := ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  let b : IrreducibleCloseds P := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hab : a < b := hlt
  have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim P := by
    show ((1 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (IrreducibleCloseds P)
    rw [Order.le_krullDim_iff]
    exact ⟨RelSeries.mk 1 ![a, b] (by intro i; fin_cases i; exact hab), rfl⟩
  rw [hd] at h1
  exact absurd h1 (by norm_num)

theorem finite_closed_of_dim_zero [TopologicalSpace.NoetherianSpace X] {P : Set X}
    (hP : IsClosed P) (hd : topologicalKrullDim P = (0 : ℕ)) :
    P.Finite ∧ ∀ x ∈ P, IsClosed ({x} : Set X) := by
  have hcl : ∀ x ∈ P, IsClosed ({x} : Set X) := fun x hx => by
    have h1 := pt_closed_of_dim_zero hd ⟨x, hx⟩
    have h2 := hP.isClosedEmbedding_subtypeVal.isClosedMap _ h1
    simpa using h2
  refine ⟨?_, hcl⟩
  haveI : TopologicalSpace.NoetherianSpace P := inferInstance
  haveI : QuasiSober P := hP.isClosedEmbedding_subtypeVal.quasiSober
  have hfin : (irreducibleComponents P).Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hU : (⋃₀ irreducibleComponents P) = (Set.univ : Set P) := sUnion_irreducibleComponents
  have hcomp : ∀ C ∈ irreducibleComponents P, C.Finite := by
    intro C hC
    obtain ⟨g, hg⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
    have hC' : C = closure {g} := hg.def.symm
    rw [hC', (pt_closed_of_dim_zero hd g).closure_eq]
    exact Set.finite_singleton g
  have : (Set.univ : Set P).Finite := hU ▸ hfin.sUnion hcomp
  have h2 := this.image Subtype.val
  simpa using h2

end KLOS.Link.TransvProofs

end
