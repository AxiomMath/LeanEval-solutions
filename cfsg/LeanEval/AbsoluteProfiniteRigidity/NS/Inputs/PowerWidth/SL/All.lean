module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.SL.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.SL.Eigen

/-! # `SL_n(K)`: the three regimes combined (node `pw-sl-all`) -/

public section

namespace NikolovSegal.PowerWidth

/-- For each `q` there are `m₀` and `K₀ : ℕ → ℕ` such that `SL_n(K)` has `q`-power width `≤ 32` when
`n ≥ m₀`, or `char K ∤ q`, or `|K| > K₀ n`. -/
theorem sl_powWidth (q : ℕ) (hq : 0 < q) : ∃ (m₀ : ℕ) (K₀ : ℕ → ℕ), ∀ (n : ℕ) (K : Type*)
    [Field K] [Fintype K], (m₀ ≤ n ∨ ¬ ringChar K ∣ q ∨ K₀ n < Fintype.card K) →
      PowWidthLE (Matrix.SpecialLinearGroup (Fin n) K) q 32 := by
  obtain ⟨m₀, hm₀⟩ := sl_powWidth_largeRank q hq
  choose K₀ hK₀ using fun n : ℕ => exists_coprime_dvd_large q (2 * n) hq
  refine ⟨m₀, K₀, fun n K _ _ h => ?_⟩
  rcases h with h | h | h
  · exact hm₀ n h K
  · exact (sl_powWidth_of_not_dvd q n K h).mono (by norm_num)
  · by_cases hp : ringChar K ∣ q
    · obtain ⟨f, hprime, hf⟩ := FiniteField.card K (ringChar K)
      obtain ⟨e, he, hcop, hen⟩ := hK₀ n (ringChar K) f hprime hp (by rw [← hf]; exact h)
      refine (sl_powWidth_of_coprime_dvd q n K e ?_ hcop hen).mono (by norm_num)
      rw [hf]; exact he
    · exact (sl_powWidth_of_not_dvd q n K hp).mono (by norm_num)

end NikolovSegal.PowerWidth
