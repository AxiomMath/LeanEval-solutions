module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicDict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicBasic

set_option maxSynthPendingDepth 3

/-!
# Consequences of the degree formula for zeros

From `ConicDict.zero_degree` (zeros of a transcendental function have degree `[F : k(g)]`) we derive the
existence of places, the degree formula for principal divisors, and that functions without zeros
and poles are constant.
-/

@[expose] public noncomputable section

open KLOS.TrueMembers

namespace KLOS.ConicExt

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

theorem adjoin_inv_eq (g : F) :
    IntermediateField.adjoin k {g⁻¹} = IntermediateField.adjoin k {g} := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k g)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := inv_mem (IntermediateField.mem_adjoin_simple_self k g⁻¹)
    simpa using this

theorem finsum_nplace_eq_zero {S : Set (F → ℤ)} {f : (F → ℤ) → ℤ}
    (h : ∀ w, NPlace k w ∧ w ∈ S → False) :
    ∑ᶠ (w : F → ℤ) (_ : NPlace k w ∧ w ∈ S), f w = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
  rw [finsum_eq_if]
  exact if_neg fun hw => h w hw

theorem transcendental_exists_pos [CharZero k] (hconic : IsConicField k F)
    (h1 : Algebra.trdeg k F = 1) (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F))
    {g : F} (hg : Transcendental k g) : ∃ w : F → ℤ, NPlace k w ∧ 0 < w g := by
  classical
  obtain ⟨hfd, -, hsum⟩ := zero_degree hconic h1 hk hg
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k {g}) F :=
    Module.finrank_pos
  by_contra hno
  push Not at hno
  have := finsum_nplace_eq_zero (k := k) (S := {w : F → ℤ | 0 < w g}) (f := fun w => w g * (resDeg k w : ℤ))
    (fun w hw => by have := hno w hw.1; have := hw.2; simp at this; omega)
  simp only [Set.mem_setOf_eq] at this
  rw [this] at hsum
  omega

/-- **A place exists.** -/
theorem exists_nplace [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) :
    ∃ w : F → ℤ, NPlace k w := by
  have hc := hconic
  obtain ⟨a, b, x, y, ha, hb, hx, -, -⟩ := hc
  obtain ⟨w, hw, -⟩ := transcendental_exists_pos hconic h1 hk hx
  exact ⟨w, hw⟩


/-- **Degree of principal divisors.** -/
theorem principal_degree_zero [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) {g : F} (hg : g ≠ 0) :
    {w : F → ℤ | NPlace k w ∧ w g ≠ 0}.Finite ∧
      ∑ᶠ (w : F → ℤ) (_ : NPlace k w), w g * (resDeg k w : ℤ) = 0 := by
  classical
  by_cases hal : IsAlgebraic k g
  · obtain ⟨c, rfl⟩ := hk g hal
    have hc : c ≠ 0 := fun h => hg (by simp [h])
    have hz : ∀ w : F → ℤ, NPlace k w → w (algebraMap k F c) = 0 := fun w hw => hw.1.const c hc
    refine ⟨?_, ?_⟩
    · convert Set.finite_empty
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw
      simp [hz w hw]
    · refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
      rw [finsum_eq_if]
      by_cases hw : NPlace k w
      · simp [hz w hw, hw]
      · simp [hw]
  · have ht : Transcendental k g := hal
    have ht' : Transcendental k g⁻¹ := fun h => ht (by simpa using h.inv)
    obtain ⟨-, hfin1, hs1⟩ := zero_degree hconic h1 hk ht
    obtain ⟨-, hfin2, hs2⟩ := zero_degree hconic h1 hk ht'
    rw [adjoin_inv_eq] at hs2
    have hinv : ∀ w : F → ℤ, NPlace k w → w g⁻¹ = -w g := fun w hw => hw.1.inv hg
    refine ⟨?_, ?_⟩
    · refine (hfin1.union hfin2).subset fun w hw => ?_
      obtain ⟨hwn, hw0⟩ := hw
      rcases lt_or_gt_of_ne hw0 with h | h
      · right; exact ⟨hwn, by rw [hinv w hwn]; omega⟩
      · left; exact ⟨hwn, h⟩
    · have hpt : ∀ w : F → ℤ, (∑ᶠ (_ : NPlace k w), w g * (resDeg k w : ℤ)) =
          (∑ᶠ (_ : NPlace k w ∧ 0 < w g), w g * (resDeg k w : ℤ)) -
            (∑ᶠ (_ : NPlace k w ∧ 0 < w g⁻¹), w g⁻¹ * (resDeg k w : ℤ)) := by
        intro w
        simp only [finsum_eq_if]
        by_cases hw : NPlace k w
        · have := hinv w hw
          rcases lt_trichotomy (w g) 0 with h | h | h
          · have h' : 0 < w g⁻¹ := by omega
            have e1 : ¬ 0 < w g := by omega
            simp only [hw, h', e1, true_and, if_true, if_false]
            rw [this]; ring
          · simp [hw, h, this]
          · have h' : ¬ 0 < w g⁻¹ := by omega
            simp [hw, h, h']
        · simp [hw]
      rw [finsum_congr hpt]
      rw [finsum_sub_distrib]
      · rw [hs1, hs2]; simp
      · exact (hfin1.subset fun w hw => by
          by_contra hn
          exact hw (by simp only [finsum_eq_if]; exact if_neg hn))
      · exact (hfin2.subset fun w hw => by
          by_contra hn
          exact hw (by simp only [finsum_eq_if]; exact if_neg hn))

/-- **A function without zeros and poles is constant.** -/
theorem const_of_units [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) {g : F}
    (hg : ∀ w : F → ℤ, NPlace k w → w g = 0) : g ∈ Set.range (algebraMap k F) := by
  by_cases hal : IsAlgebraic k g
  · exact hk g hal
  · exfalso
    obtain ⟨w, hw, hpos⟩ := transcendental_exists_pos hconic h1 hk (show Transcendental k g from hal)
    have := hg w hw
    omega

end KLOS.ConicExt

end
