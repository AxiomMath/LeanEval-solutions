module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Reduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.StepGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.GoodTuple

set_option maxSynthPendingDepth 3

/-!
# One step of the Bertini chain with base set `P`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Bertini KLOS.Bertini.Tuple
  Stacks.Chow Stacks.Ample

universe u

namespace KLOS.P648.Hodge

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X]

/-- One cutting step: from the generic point `w` of an irreducible closed set of dimension `n`
with `GI`, produce a section `y ∈ V_m(P)` and the generic point `w'` of `closure {w} ∩ Z(y)`. -/
theorem chain_step [CharZero k] [IsProper f] (H : X.Modules) [IsInvertibleModule X H]
    (hH : Stacks.Ample.IsAmple X H) (P : Set X) (b : ℕ)
    (hPb : topologicalKrullDim (closure P) ≤ (b : WithBot ℕ∞)) (m : ℤ)
    (hm : Step.GoodDeg f H P m)
    (hLm : Scheme.Modules.IsAmple X (tensorPowModule X H m))
    [FiniteDimensional k (Step.VS f H P m)] (w : X) (n : ℕ) (hw : height w = (n : ℕ∞))
    (hn : b + 2 ≤ n) (hGI : GI f (integralComponentAt w)) :
    ∃ (y : Step.VS f H P m) (w' : X), height w' = ((n - 1 : ℕ) : ℕ∞) ∧
      w ∉ KLOS.Bertini.zeroLocus (tensorPowModule X H m) (KLOS.Bertini.sec y) ∧
      closure {w'} = closure {w} ∩ KLOS.Bertini.zeroLocus (tensorPowModule X H m) (KLOS.Bertini.sec y) ∧
      GI f (integralComponentAt w') ∧
      ∃ ξ : (cutDivisor (tensorPowModule X H m) (KLOS.Bertini.sec y) w).subscheme,
        ((cutDivisor (tensorPowModule X H m) (KLOS.Bertini.sec y) w).subschemeι ≫
            (integralComponentAt w).subschemeι) ξ = w' ∧
          IsField ((cutDivisor (tensorPowModule X H m) (KLOS.Bertini.sec y) w).subscheme.presheaf.stalk ξ) := by
  haveI : Infinite k := CharZero.infinite k
  haveI : LocallyOfFiniteType f := inferInstance
  set D := integralComponentAt w with hDdef
  set L := tensorPowModule X H m with hLdef
  have hDsupp : (D.support : Set X) = closure {w} := coe_support_integralComponentAt w
  have hDdim : topologicalKrullDim (D.support : Set X) = (n : WithBot ℕ∞) := by
    rw [hDsupp, topologicalKrullDim_closure_singleton_eq_height, hw]; rfl
  have h1 := StepB.isGeneral_step_base hH P b hPb m hm D hGI (by rw [hDdim]; exact_mod_cast (by omega : b + 2 ≤ n))
  have hred : GeometricallyReduced (D.subschemeι ≫ f) := geometricallyReduced_integralComponentAt f w
  obtain ⟨hgen, himm⟩ := hm
  have h2 := Bertini.S16.geomReduced_general_at f
    (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) D hred m hgen himm
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := (h1.and h2).exists
  let J : X.IdealSheafData := D ⊔ zeroSchemeOfSection X L (KLOS.Bertini.sec y)
  have hJsupp : (J.support : Set X) = (D.support : Set X) ∩ KLOS.Bertini.zeroLocus L (KLOS.Bertini.sec y) := by
    simp only [J, Scheme.IdealSheafData.support_sup]
    rfl
  have hJGI : GI f J := by
    have := hy1 J rfl
    exact this
  have hirr : IsIrreducible ((D.support : Set X) ∩ KLOS.Bertini.zeroLocus L (KLOS.Bertini.sec y)) := by
    rw [← hJsupp]; exact hJGI.isIrreducible
  have hTc : IsClosed (D.support : Set X) := D.support.isClosed
  have hSc : IsClosed (KLOS.Bertini.zeroLocus L (KLOS.Bertini.sec y)) := (zeroSchemeOfSection X L (KLOS.Bertini.sec y)).support.isClosed
  obtain ⟨w', hw'⟩ := QuasiSober.sober hirr.closure isClosed_closure
  have hcl : closure ({w'} : Set X) = closure {w} ∩ KLOS.Bertini.zeroLocus L (KLOS.Bertini.sec y) := by
    rw [hw'.def, ← hDsupp]; exact (hTc.inter hSc).closure_eq
  have hirrD := hGI.isIrreducible
  have hn1 : 1 ≤ n := by omega
  have hdimS : topologicalKrullDim (closure {w} ∩ KLOS.Bertini.zeroLocus L (KLOS.Bertini.sec y) : Set X) =
      ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hDsupp]
    refine le_antisymm ?_ ?_
    · exact topologicalKrullDim_inter_le hTc hirrD hSc hy2 (d := n) hn1 hDdim
    · exact KLOS.Bertini.Tuple.Proved.dim_inter_zeroLocus_ge f hLm D hirrD n hn1 hDdim (KLOS.Bertini.sec y)
  have hh : ((height w' : ℕ∞) : WithBot ℕ∞) = (((n - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [← topologicalKrullDim_closure_singleton_eq_height, hcl, hdimS]; rfl
  have hhw' : height w' = ((n - 1 : ℕ) : ℕ∞) := WithBot.coe_injective hh
  have hwz : w ∉ KLOS.Bertini.zeroLocus L (KLOS.Bertini.sec y) := fun hwz =>
    hy2 (by rw [hDsupp]; exact closure_minimal (Set.singleton_subset_iff.2 hwz) hSc)
  have hJ' : GI f (integralComponentAt w') := by
    refine hy1 _ ?_
    apply TopologicalSpace.Closeds.ext
    rw [coe_support_integralComponentAt, hcl, hJsupp, hDsupp]
  have hw'W : w' ∉ ((Scheme.IdealSheafData.vanishingIdeal
      (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)).support : Set X) := by
    intro h
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
    have hsub : closure ({w'} : Set X) ⊆ closure P :=
      closure_minimal (Set.singleton_subset_iff.2 h) isClosed_closure
    have h3 := dim_closure_le_of_subset hsub
    have h4 : ((height w' : ℕ∞) : WithBot ℕ∞) ≤ (b : WithBot ℕ∞) := h3.trans hPb
    rw [hh] at h4
    have h5 : ((n - 1 : ℕ) : ℕ∞) ≤ (b : ℕ∞) := WithBot.coe_le_coe.1 h4
    have h6 : n - 1 ≤ b := by exact_mod_cast h5
    omega
  haveI : IsInvertibleModule X L := Stacks.Ample.isInvertibleModule_tensorPowModule X H m
  exact ⟨y, w', hhw', hwz, hcl, hJ', exists_field_cutDivisor f L (KLOS.Bertini.sec y) w w' hwz hcl _ hw'W hy3⟩

end KLOS.P648.Hodge

end
