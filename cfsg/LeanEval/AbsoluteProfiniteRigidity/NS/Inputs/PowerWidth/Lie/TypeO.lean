module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeO.Bridge
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.TypeB2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main

/-! # Types B (odd characteristic), D, ²D (orthogonal) (node `pw-lie-o`; see `tasks/pw-lie-o.md`)

`B_r` (`r ≥ 3`, `q` odd), `D_r`, `²D_r` (`r ≥ 4`): `Ω` in the uniform model, width `544` as soon as
`SL_m(K)` has width 32 (`sl_powWidth`), `m = r` resp. `r - 1`. `B₂` is `PSp₄`: helper `B2`. -/

public section

namespace NikolovSegal.PowerWidth

open TauCeti OmPow

/-- `SL_M(K)` has width 32 unless `(M, |K|)` is in the small range. -/
theorem sl_width_of_range {q m₀ : ℕ} {K₀ : ℕ → ℕ}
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

theorem typeO_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => (∃ r q', i = .B r q' ∧ q'.p ≠ 2) ∨ (∃ r q', i = .D r q') ∨ (∃ r q', i = .twistedD r q')) := by
  classical
  obtain ⟨m₀, K₀, hSL⟩ := sl_powWidth q hq
  obtain ⟨h₂, E₂, hE₂, H₂⟩ := typeB2odd_powWidth q hq
  set K₁ := (Finset.range (m₀ + 1)).sup K₀ with hK₁def
  have hK₁ : ∀ n ≤ m₀, K₀ n ≤ K₁ := fun n hn =>
    Finset.le_sup (f := K₀) (Finset.mem_range.2 (by omega))
  let S : Set (ℕ × PrimePower) := Set.Iic (m₀ + 1) ×ˢ {q' | q'.card ≤ K₁}
  have hS : S.Finite := (Set.finite_Iic _).prod (Quasisimple.LieOut.finite_primePower K₁)
  refine ⟨max 544 h₂, (fun x : ℕ × PrimePower => LieTypeIndex.B x.1 x.2) '' S ∪
    (fun x : ℕ × PrimePower => LieTypeIndex.D x.1 x.2) '' S ∪
    (fun x : ℕ × PrimePower => LieTypeIndex.twistedD x.1 x.2) '' S ∪ E₂,
    ((hS.image _).union (hS.image _) |>.union (hS.image _)).union hE₂, ?_⟩
  intro d hd hdE
  have hdE1 : d.1 ∉ (fun x : ℕ × PrimePower => LieTypeIndex.B x.1 x.2) '' S :=
    fun h => hdE (Or.inl (Or.inl (Or.inl h)))
  have hdE2 : d.1 ∉ (fun x : ℕ × PrimePower => LieTypeIndex.D x.1 x.2) '' S :=
    fun h => hdE (Or.inl (Or.inl (Or.inr h)))
  have hdE3 : d.1 ∉ (fun x : ℕ × PrimePower => LieTypeIndex.twistedD x.1 x.2) '' S :=
    fun h => hdE (Or.inl (Or.inr h))
  have hdE4 : d.1 ∉ E₂ := fun h => hdE (Or.inr h)
  rcases hd with ⟨r, q', hd, hp⟩ | ⟨r, q', hd⟩ | ⟨r, q', hd⟩
  · by_cases hr : r = 2
    · subst hr
      exact (H₂ d ⟨q', hd, hp⟩ hdE4).mono (le_max_right _ _)
    · have hr3 : 3 ≤ r := by
        have hv' : (LieTypeIndex.B r q').Valid := hd ▸ d.2
        have h2r : 2 ≤ r := ((LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv').1).1
        omega
      refine (powWidthLE_typeB_odd q d r q' hd hp hr3 ?_).mono (le_max_left _ _)
      intro K _ _ hc
      refine sl_width_of_range hSL K₁ hK₁ (c := q'.card) (fun hM => ?_) K ?_
      · by_contra hle
        push Not at hle
        exact hdE1 ⟨(r, q'), ⟨by simp [S]; omega, hle⟩, hd.symm⟩
      · rw [hc]; obtain ⟨d, hv⟩ := d; simp only at hd; subst hd
        simp [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_B]
  · have hr4 : 4 ≤ r := by
      have hv' : (LieTypeIndex.D r q').Valid := hd ▸ d.2
      exact (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv').1
    refine (powWidthLE_typeD q d r q' hd ?_).mono (le_max_left _ _)
    intro K _ _ hc
    refine sl_width_of_range hSL K₁ hK₁ (c := q'.card) (fun hM => ?_) K ?_
    · by_contra hle
      push Not at hle
      exact hdE2 ⟨(r, q'), ⟨by simp [S]; omega, hle⟩, hd.symm⟩
    · rw [hc]; obtain ⟨d, hv⟩ := d; simp only at hd; subst hd
      simp [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_D]
  · have hr4 : 4 ≤ r := by
      have hv' : (LieTypeIndex.twistedD r q').Valid := hd ▸ d.2
      exact (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv').1
    refine (powWidthLE_typeTwistedD q d r q' hd ?_).mono (le_max_left _ _)
    intro K _ _ hc
    refine sl_width_of_range hSL K₁ hK₁ (c := q'.card) (fun hM => ?_) K ?_
    · by_contra hle
      push Not at hle
      exact hdE3 ⟨(r, q'), ⟨by simp [S]; omega, hle⟩, hd.symm⟩
    · rw [hc]; obtain ⟨d, hv⟩ := d; simp only at hd; subst hd
      simp [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_twistedD]

end NikolovSegal.PowerWidth
