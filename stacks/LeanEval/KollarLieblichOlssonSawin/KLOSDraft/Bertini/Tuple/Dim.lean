module

public import Mathlib.Topology.KrullDimension
public import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints

set_option maxSynthPendingDepth 3

/-!
# A proper closed subset of an irreducible closed set has smaller dimension
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.Tuple

open TopologicalSpace Order

/-- If `T` is irreducible and closed of dimension `d ≥ 1` and the closed set `S` does not contain
`T`, then `T ∩ S` has dimension `≤ d - 1`. -/
theorem topologicalKrullDim_inter_le {X : Type*} [TopologicalSpace X] {T S : Set X}
    (hTc : IsClosed T) (hT : IsIrreducible T) (hS : IsClosed S) (hne : ¬ T ⊆ S) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : topologicalKrullDim T = (d : WithBot ℕ∞)) :
    topologicalKrullDim (T ∩ S : Set X) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  let Tc : IrreducibleCloseds X := ⟨T, hT, hTc⟩
  have hh : (Order.height Tc : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
    rw [← hd]
    exact (Stacks.Algebraization.CurveThroughPoints.topologicalKrullDim_eq_height Tc).symm
  have hhN : Order.height Tc = (d : ℕ∞) := by exact_mod_cast hh
  let g : IrreducibleCloseds (T ∩ S : Set X) → IrreducibleCloseds X := fun A =>
    ⟨Subtype.val '' (A : Set (T ∩ S : Set X)),
      A.isIrreducible.image _ continuous_subtype_val.continuousOn,
      (hTc.inter hS).isClosedMap_subtype_val _ A.isClosed⟩
  have hg : StrictMono g := fun A B hAB => by
    show (g A : Set X) ⊂ (g B : Set X)
    exact Subtype.val_injective.image_strictMono (SetLike.coe_ssubset_coe.mpr hAB)
  have hlt : ∀ A, g A < Tc := fun A => by
    refine lt_of_le_of_ne ?_ ?_
    · show (g A : Set X) ⊆ T
      rintro _ ⟨x, -, rfl⟩
      exact x.2.1
    · intro h
      apply hne
      have : (Tc : Set X) = g A := by rw [h]
      intro x hx
      have hx' : x ∈ (g A : Set X) := by rw [← this]; exact hx
      obtain ⟨y, -, rfl⟩ := hx'
      exact y.2.2
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  have hlast : (p.map g hg).last < Tc := hlt _
  let q := (p.map g hg).snoc Tc hlast
  have hq : q.length ≤ Order.height Tc := length_le_height (by simp [q])
  have : p.length + 1 ≤ d := by
    have h1 : ((p.length + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := by
      rw [← hhN]
      simpa [q, RelSeries.snoc_length] using hq
    exact_mod_cast h1
  have : p.length ≤ d - 1 := by omega
  exact_mod_cast this

end KLOS.Bertini.Tuple

end
