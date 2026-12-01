module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.QCartier
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.DetectAvoid

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# 8.5.15 (⇐), first half: `AmpleCrit` implies `ℚ`-Cartier (helpers for `Recog.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Classical

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem supp_ofSet {S : Set (CodimOne X)} :
    Div.supp (Div.ofSet S) = ⋃ y ∈ S, closure {y.1} := by
  have : Function.support (Div.ofSet S) = S := by
    ext y; by_cases hy : y ∈ S <;> simp [Div.ofSet, hy]
  simp only [Div.supp, this]

theorem ofSet_nonneg (S : Set (CodimOne X)) : 0 ≤ Div.ofSet S := by
  intro y; by_cases hy : y ∈ S <;> simp [Div.ofSet, hy]

theorem primeDiv_isFin' (x : CodimOne X) : (primeDiv x).IsFin :=
  (Set.finite_singleton x).subset fun y hy => by
    by_contra h
    exact hy (by simp [primeDiv, Pi.single_eq_of_ne (show y ≠ x from h)])

theorem ofSet_isFin {S : Set (CodimOne X)} (hS : S.Finite) : (Div.ofSet S).IsFin := by
  have : Function.support (Div.ofSet S) = S := by
    ext y; by_cases hy : y ∈ S <;> simp [Div.ofSet, hy]
  rw [Div.IsFin, this]; exact hS

theorem exists_closed_ne (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X) (p : X)
    (hp : IsClosed ({p} : Set X)) :
    ∃ q : X, IsClosed ({q} : Set X) ∧ q ≠ p := by
  haveI := hX.isProper
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hne : ({p}ᶜ : Set X).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    haveI : Subsingleton X := ⟨fun a b => by
      have ha : a ∈ ({p} : Set X) := by rw [h]; trivial
      have hb : b ∈ ({p} : Set X) := by rw [h]; trivial
      exact ha.trans hb.symm⟩
    haveI : DiscreteTopology X := inferInstance
    have := topologicalKrullDim_zero_of_discreteTopology X
    have h3 : (3 : WithBot ℕ∞) ≤ 0 := le_trans hn3 this
    exact absurd h3 (by norm_num)
  obtain ⟨q, hq1, hq2⟩ := nonempty_inter_closedPoints hne hp.isOpen_compl.isLocallyClosed
  exact ⟨q, hq2, hq1⟩

theorem isQCartier_of_ampleCrit_aux (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (x : CodimOne X) (h : AmpleCrit X x) : IsQCartier (primeDiv x) := by
  haveI := hX.isProper
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  refine isQCartier_of_closed (primeDiv_isFin' x) fun p hp => ?_
  obtain ⟨q, hq, hqp⟩ := exists_closed_ne hX hn3 p hp
  obtain ⟨Z, hZd, hZdet, hpZ, hqZ⟩ := exists_detecting_avoiding hX hn3 x p q hp hq hqp.symm
  obtain ⟨H', ⟨S, hSfin, hS⟩, hHZ, hpH, hqH⟩ := h Z hZd p q hp hq hqp.symm hpZ hqZ
  have hsupp : Div.supp (Div.ofSet S) = H' := by rw [supp_ofSet, hS]
  have hsim := hZdet (Div.ofSet S) (ofSet_nonneg S) (ofSet_isFin hSfin)
    (by rw [hsupp]; exact hHZ.symm)
  exact exists_cartierAt_of_linSimilar (ofSet_nonneg S) p (by rw [hsupp]; exact hpH) hsim

end KLOS.Lsim

end
