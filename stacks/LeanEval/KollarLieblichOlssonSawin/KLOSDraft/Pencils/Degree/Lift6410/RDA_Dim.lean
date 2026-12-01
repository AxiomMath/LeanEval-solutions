module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace

set_option maxSynthPendingDepth 3

/-!
# A proper closed subset of an irreducible noetherian space of Krull dimension one is finite
-/

@[expose] public noncomputable section

open TopologicalSpace Order

namespace KLOS.Lift6410.RDG

theorem subsingleton_of_irreducible_closed_ne_univ {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [T0Space X] [IrreducibleSpace X] (hdim : topologicalKrullDim X ≤ 1) (T : Set X)
    (hT : IsIrreducible T) (hc : IsClosed T) (hne : T ≠ Set.univ) : T.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober hT hc
  have hζ' : closure {ζ} = T := hζ
  obtain ⟨w, hw, hwζ⟩ : ∃ w ∈ T, w ≠ ζ := by
    by_cases h : x = ζ
    · exact ⟨y, hy, fun h' => hxy (h.trans h'.symm)⟩
    · exact ⟨x, hx, h⟩
  have hlt1 : closure {w} ⊂ T := by
    refine lt_of_le_of_ne (closure_minimal (Set.singleton_subset_iff.2 hw) hc) fun h => hwζ ?_
    rw [← hζ'] at h
    exact (inseparable_iff_closure_eq.2 h).eq
  let a : IrreducibleCloseds X := ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
  let b : IrreducibleCloseds X := ⟨T, hT, hc⟩
  let c : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hab : a < b := hlt1
  have hbc : b < c := lt_of_le_of_ne (fun _ _ => Set.mem_univ _) fun h =>
    hne (congrArg IrreducibleCloseds.carrier h)
  let p : LTSeries (IrreducibleCloseds X) :=
    RelSeries.mk 2 ![a, b, c] (by
      intro i
      fin_cases i
      · exact hab
      · exact hbc)
  have h2 : ((2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    have := LTSeries.length_le_krullDim p
    simpa [p, topologicalKrullDim] using this
  have := h2.trans hdim
  norm_num at this

theorem finite_of_ne_univ_closed {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [T0Space X] [IrreducibleSpace X] [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    (Z : Set X) (hZ : IsClosed Z) (hne : Z ≠ Set.univ) : Z.Finite := by
  obtain ⟨S, hSfin, hS, hirr, hZS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  rw [hZS]
  refine hSfin.sUnion fun T hT => ?_
  have hTZ : T ⊆ Z := hZS ▸ Set.subset_sUnion_of_mem hT
  exact (subsingleton_of_irreducible_closed_ne_univ hdim T (hirr T hT) (hS T hT)
    (fun h => hne (Set.eq_univ_of_univ_subset (h ▸ hTZ)))).finite

end KLOS.Lift6410.RDG

end
