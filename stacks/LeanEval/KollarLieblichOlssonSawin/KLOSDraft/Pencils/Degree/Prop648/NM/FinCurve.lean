module

public import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
public import StacksFrontier.AlgebraicGeometry.ComponentDegrees.CyclePresentation
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.DimGe

set_option maxSynthPendingDepth 3

/-!
# A curve through two closed points of an irreducible closed subset, inside the subset

Variant of `Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem` that records that the
curve lies in the given irreducible closed subset, together with the integral closed subscheme
built from it.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton coe_closureSingleton)
open Stacks.Algebraization.CurveThroughPoints

universe u

namespace KLOS.P648.NM

variable {k : Type u} [Field k] {Y : Scheme.{u}}

private theorem closureSingleton_le' {W : IrreducibleCloseds Y} {x : Y} (hx : x ∈ (W : Set Y)) :
    closureSingleton x ≤ W := by
  rw [← SetLike.coe_subset_coe, coe_closureSingleton]
  exact closure_minimal (Set.singleton_subset_iff.mpr hx) W.isClosed'

theorem exists_dim_one_le_of_mem (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (W : IrreducibleCloseds Y)
    {p q : Y} (hpW : p ∈ (W : Set Y)) (hqW : q ∈ (W : Set Y)) (hp : IsClosed ({p} : Set Y))
    (hq : IsClosed ({q} : Set Y)) (hpq : p ≠ q) :
    ∃ C : IrreducibleCloseds Y, C ≤ W ∧ topologicalKrullDim (C : Set Y) = 1 := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have hfin : Order.height W ≠ ⊤ := by
    have h1 := Order.height_le_krullDim W
    have h2 := topologicalKrullDim_ne_top_of_locallyOfFiniteType k f
    intro h
    rw [h] at h1
    exact h2 (top_le_iff.mp h1)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Order.height W ≤ N := ⟨(Order.height W).toNat,
    (ENat.coe_toNat hfin).ge⟩
  induction N generalizing W with
  | zero =>
    exfalso
    have hW0 : Order.height W = 0 := nonpos_iff_eq_zero.mp (by exact_mod_cast hN)
    have hmin : ∀ C : IrreducibleCloseds Y, C ≤ W → C = W := fun C hC => by
      by_contra hne
      have := Order.height_strictMono (lt_of_le_of_ne hC hne)
        ((Order.height_mono hC).trans_lt (lt_top_iff_ne_top.mpr (by simp [hW0])))
      rw [hW0] at this
      exact not_lt_zero this
    have hp' := hmin (closureSingleton p) (closureSingleton_le' hpW)
    have hq' := hmin (closureSingleton q) (closureSingleton_le' hqW)
    have : closure ({p} : Set Y) = closure {q} := by
      rw [← coe_closureSingleton, ← coe_closureSingleton, hp', hq']
    rw [hp.closure_eq, hq.closure_eq, Set.singleton_eq_singleton_iff] at this
    exact hpq this
  | succ N ih =>
    by_cases h2 : 2 ≤ topologicalKrullDim (W : Set Y)
    · obtain ⟨t, htW, hne, htp, htq⟩ := exists_specializes_specializes f W h2 hpW hqW hp hq
      have hTW : closureSingleton t < W := by
        refine lt_of_le_of_ne (closureSingleton_le' htW) fun h => hne ?_
        rw [← coe_closureSingleton, h]
      have hlt := Order.height_strictMono hTW (lt_of_le_of_lt (Order.height_mono hTW.le)
        (lt_top_iff_ne_top.mpr hfin))
      have e1 : p ∈ (closureSingleton t : Set Y) := by
        rw [coe_closureSingleton]
        exact specializes_iff_mem_closure.mp htp
      have e2 : q ∈ (closureSingleton t : Set Y) := by
        rw [coe_closureSingleton]
        exact specializes_iff_mem_closure.mp htq
      have e3 : Order.height (closureSingleton t) ≤ N :=
        Order.le_of_lt_succ (by simpa using lt_of_lt_of_le hlt hN)
      obtain ⟨C, hCle, hC⟩ := ih (closureSingleton t) e1 e2 (ne_top_of_lt hlt) e3
      exact ⟨C, hCle.trans hTW.le, hC⟩
    · refine ⟨W, le_rfl, ?_⟩
      push Not at h2
      rw [topologicalKrullDim_eq_height] at h2 ⊢
      have hlt : closureSingleton p < W := by
        refine lt_of_le_of_ne (closureSingleton_le' hpW) fun h => ?_
        have hqp : q ∈ (closureSingleton p : Set Y) := h ▸ hqW
        rw [coe_closureSingleton, hp.closure_eq] at hqp
        exact hpq hqp.symm
      have h1 : 1 ≤ Order.height W := by
        have := Order.height_strictMono hlt (lt_of_le_of_lt (Order.height_mono hlt.le)
          (lt_top_iff_ne_top.mpr hfin))
        exact Order.one_le_iff_pos.mpr (lt_of_le_of_lt bot_le this)
      have h2' : Order.height W ≤ 1 := by
        have : ((Order.height W : ℕ∞) : WithBot ℕ∞) < ((2 : ℕ∞) : WithBot ℕ∞) := h2
        have h3 : Order.height W < 2 := WithBot.coe_lt_coe.mp this
        exact Order.le_of_lt_succ (by simpa [one_add_one_eq_two] using h3)
      exact_mod_cast le_antisymm h2' h1

/-- An irreducible closed subset of dimension one is the image of an integral closed subscheme of
dimension one. -/
theorem exists_integral_closedImmersion_of_irreducibleCloseds (C : IrreducibleCloseds Y)
    (hC : topologicalKrullDim (C : Set Y) = 1) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ Y) (_ : IsClosedImmersion j) (_ : IsIntegral Z),
      topologicalKrullDim Z = ((1 : ℕ) : WithBot ℕ∞) ∧ Set.range j.base = (C : Set Y) := by
  set I : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (X := Y) ⟨C, C.isClosed'⟩
  have hrange : Set.range I.subschemeι.base = (C : Set Y) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    simp [C.isClosed'.closure_eq]
  refine ⟨I.subscheme, I.subschemeι, inferInstance,
    KLOS.Bertini.Tuple.Proved.isIntegral_subscheme_vanishingIdeal C.isClosed' C.isIrreducible', ?_,
    hrange⟩
  have : topologicalKrullDim I.subscheme = topologicalKrullDim (C : Set Y) :=
    (IsHomeomorph.topologicalKrullDim_eq _
      (IsPreimmersion.isEmbedding I.subschemeι).toHomeomorph.isHomeomorph).trans
    (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.setCongr hrange).isHomeomorph)
  rw [this, hC]; rfl

end KLOS.P648.NM

end
