module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.BoundedZeros

set_option maxSynthPendingDepth 3

/-!
# Assembly of N-6.3.4' (⇒)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem exists_nonconstant_mem (F : PencilField f) (hF : F.IsPencil f) :
    letI := functionFieldAlgebra f
    ∃ t ∈ F, t ∉ Set.range (algebraMap k X.functionField) := by
  letI := functionFieldAlgebra f
  by_contra hcon
  push Not at hcon
  have hF1 : Algebra.trdeg k F = 1 := hF
  have halg : Algebra.IsAlgebraic k F := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, ha⟩ := hcon x.1 x.2
    have : x = algebraMap k F a := Subtype.ext ha.symm
    rw [this]
    exact isAlgebraic_algebraMap a
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k (∅ : Set F)) F :=
    ⟨fun x => (halg.isAlgebraic x).extendScalars (algebraMap k _).injective⟩
  have h0 := Algebra.IsAlgebraic.trdeg_le_cardinalMk k (A := F) (∅ : Set F)
  rw [hF1] at h0
  simp at h0

theorem singleton_mem_pTPencil (F : PencilField f) {y : CodimOne X} (hv : pVertical f F y)
    (hsub : (pComponents f F y).Subsingleton) : {y} ∈ pTPencil f F := by
  refine ⟨y, hv, ?_⟩
  ext y'
  constructor
  · rintro rfl
    exact ⟨hv, rfl, rfl⟩
  · rintro ⟨hv', hring, -⟩
    exact hsub ⟨hv', hring⟩ ⟨hv, rfl⟩

theorem exists_bounded_aux (hX : NPVar X k f) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (F : PencilField f) (hF : F.IsPencil f) :
    ∃ N : ℤ, {y : CodimOne X | {y} ∈ pTPencil f F ∧ degree k f d L y ≤ N}.Infinite := by
  obtain ⟨F', hFF', hF'P, hF'c, -, hT⟩ := exists_isRelClosed hX F hF
  rw [← hT]
  letI := functionFieldAlgebra f
  obtain ⟨t, htF, ht⟩ := exists_nonconstant_mem F' hF'P
  refine ⟨poleDeg k f d L t, ?_⟩
  choose y hy using exists_ord_pos hX ht
  have hyinj : Function.Injective y := by
    intro a b hab
    by_contra hne
    exact pRing_ne_of_ne hX F' htF ht hne (hy a) (hab ▸ hy b) (by rw [hab])
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  have hvert : ∀ a, pVertical f F' (y a) := fun a =>
    isVertical_of_ord_pos hX F' (F'.sub_mem htF (F'.algebraMap_mem a))
      (fun h => ht ⟨a, (sub_eq_zero.mp h).symm⟩) (hy a)
  have hbad := finite_reducible hX F' hF'P hF'c
  have hinf : (Set.range y \ {y | pVertical f F' y ∧ ¬ (pComponents f F' y).Subsingleton}).Infinite :=
    (Set.infinite_range_of_injective hyinj).diff hbad
  refine hinf.mono ?_
  rintro _ ⟨⟨a, rfl⟩, hnb⟩
  refine ⟨singleton_mem_pTPencil F' (hvert a) ?_, degree_le_poleDeg hX d hdX L hL ht a (hy a)⟩
  by_contra hns
  exact hnb ⟨hvert a, hns⟩

end KLOS.Pcore

end
