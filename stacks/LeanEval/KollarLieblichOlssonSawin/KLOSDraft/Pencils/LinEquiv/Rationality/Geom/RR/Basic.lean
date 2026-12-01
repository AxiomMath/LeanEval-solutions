module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.PlacesAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.Residual

set_option maxSynthPendingDepth 3

/-!
# Riemann–Roch lower bound: basic notions

`IsPl k V` : `V` is a place of `F/k`, i.e. a proper valuation subring containing `k`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Rat.RR

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- A place of `F/k`: a proper valuation subring of `F` containing `k`. -/
def IsPl (k : Type u) {F : Type u} [Field k] [Field F] [Algebra k F] (V : ValuationSubring F) :
    Prop :=
  V ≠ ⊤ ∧ ∀ a : k, algebraMap k F a ∈ V

/-- A place has a transcendental element that is a non-unit of it (a "uniformiser-like" `t`):
`t ∈ V`, `t⁻¹ ∉ V`. -/
theorem exists_zero_transcendental {V : ValuationSubring F} (hV : IsPl k V) :
    ∃ t : F, Transcendental k t ∧ t ∈ V ∧ t⁻¹ ∉ V := by
  obtain ⟨hne, hk⟩ := hV
  have : ∃ w : F, w ∉ V := by
    by_contra hcon
    push Not at hcon
    exact hne (top_unique fun w _ => hcon w)
  obtain ⟨w, hw⟩ := this
  have hwt : Transcendental k w := fun hal => hw (KLOS.Rat.mem_of_isAlgebraic V hk w hal)
  refine ⟨w⁻¹, ?_, (V.mem_or_inv_mem w).resolve_left hw |> fun h => h, by simpa using hw⟩
  intro hal
  apply hwt
  simpa using hal.inv

/-- `F` is finite over `k(t)` for `t` transcendental, `F/k` finitely generated of trdeg 1. -/
theorem finite_adjoin (hfg : (⊤ : IntermediateField k F).FG) (htr : Algebra.trdeg k F = 1) {t : F}
    (ht : Transcendental k t) : Module.Finite (IntermediateField.adjoin k {t}) F := by
  set L := IntermediateField.adjoin k {t} with hL
  haveI : Algebra.IsAlgebraic L F := KLOS.Abh.isAlgebraic_adjoin_singleton htr t ht
  obtain ⟨S, hS⟩ := hfg
  have htop : IntermediateField.adjoin L (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : (⊤ : IntermediateField k F) ≤ (IntermediateField.adjoin L (S : Set F)).restrictScalars k := by
      rw [← hS, IntermediateField.adjoin_le_iff]
      intro y hy
      exact IntermediateField.subset_adjoin L _ hy
    exact this (IntermediateField.mem_top)
  have hfd : FiniteDimensional L (IntermediateField.adjoin L (S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  rw [htop] at hfd
  exact LinearEquiv.finiteDimensional (IntermediateField.topEquiv (F := L) (E := F)).toLinearEquiv

end KLOS.Rat.RR

end
