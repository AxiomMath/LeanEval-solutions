module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeU.Bridge
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main

/-! # Type ²A, PSU_n, n ≥ 6, all fields (Recipe L with Width/SU/*, Width/CarrierU.lean). Owner ns-pw-w-basic -/

public section

namespace NikolovSegal.PowerWidth

open TauCeti UPow

/-- `SL_M(K)` has width 32 unless `(M, c)` is in the small range. -/
theorem sl_width_of_range_U {q m₀ : ℕ} {K₀ : ℕ → ℕ}
    (hSL : ∀ (n : ℕ) (K : Type) [Field K] [Fintype K],
      (m₀ ≤ n ∨ ¬ ringChar K ∣ q ∨ K₀ n < Fintype.card K) →
        PowWidthLE (Matrix.SpecialLinearGroup (Fin n) K) q 32)
    (K₁ : ℕ) (hK₁ : ∀ n ≤ m₀, K₀ n ≤ K₁) {M c : ℕ} (hM : M ≤ m₀ → K₁ < c)
    (K : Type) [Field K] [Finite K] (hc : Nat.card K = c) :
    PowWidthLE (Matrix.SpecialLinearGroup (Fin M) K) q 32 := by
  letI : Fintype K := Fintype.ofFinite K
  refine hSL M K ?_
  by_cases h : M ≤ m₀
  · right; right
    have := hM h
    have := hK₁ M h
    rw [← Nat.card_eq_fintype_card, hc]
    omega
  · left; omega

theorem typeUlarge_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => ∃ r q', i = .twistedA r q' ∧ 5 ≤ r) := by
  classical
  obtain ⟨m₀, K₀, hSL⟩ := sl_powWidth q hq
  set K₁ := (Finset.range (m₀ + 1)).sup K₀ with hK₁def
  have hK₁ : ∀ n ≤ m₀, K₀ n ≤ K₁ := fun n hn =>
    Finset.le_sup (f := K₀) (Finset.mem_range.2 (by omega))
  let S : Set (ℕ × PrimePower) := Set.Iic (2 * m₀ + 1) ×ˢ {q' | q'.card ≤ K₁}
  have hS : S.Finite := (Set.finite_Iic _).prod (Quasisimple.LieOut.finite_primePower K₁)
  refine ⟨1760, (fun x : ℕ × PrimePower => LieTypeIndex.twistedA x.1 x.2) '' S, hS.image _, ?_⟩
  rintro d ⟨r, q', hd, hr⟩ hdE
  refine powWidthLE_typeTwistedA q d r q' hd (by omega) ?_
  intro K _ _ hc
  refine sl_width_of_range_U hSL K₁ hK₁ (c := q'.card ^ 2) (fun hM => ?_) K hc
  by_contra hle
  push Not at hle
  have hle' : q'.card ≤ K₁ := by
    have : q'.card ≤ q'.card ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  exact hdE ⟨(r, q'), ⟨by simp [S]; omega, hle'⟩, hd.symm⟩

end NikolovSegal.PowerWidth
