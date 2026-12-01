module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicDerived
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicBasic

set_option maxSynthPendingDepth 3

/-!
# Divisors of functions on a function field of one variable

From the degree formula `principal_degree_zero` we build the principal divisor `pdiv g` as a
`Finsupp` and compute its degree; plus bookkeeping on degrees of effective divisors.
-/

@[expose] public noncomputable section

open KLOS.TrueMembers

namespace KLOS.ConicExt

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

open Classical in
/-- The principal divisor of `g ≠ 0` (from the finiteness of zeros and poles). -/
def pdiv [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) (g : F) (hg : g ≠ 0) : Dv F :=
  Finsupp.ofSupportFinite (fun w => if NPlace k w then w g else 0)
    ((principal_degree_zero hconic h1 hk hg).1.subset fun w hw => by
      simp only [Function.mem_support] at hw
      by_cases h : NPlace k w
      · exact ⟨h, by simpa [h] using hw⟩
      · exact absurd (by simp [h]) hw)

open Classical in
theorem pdiv_apply [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) (g : F) (hg : g ≠ 0)
    (w : F → ℤ) : pdiv hconic h1 hk g hg w = if NPlace k w then w g else 0 := rfl

theorem Dv.deg_add (D E : Dv F) : Dv.deg k (D + E) = Dv.deg k D + Dv.deg k E := by
  unfold Dv.deg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem Dv.deg_sub (D E : Dv F) : Dv.deg k (D - E) = Dv.deg k D - Dv.deg k E := by
  have h := Dv.deg_add (k := k) (D - E) E
  rw [sub_add_cancel] at h
  linarith

theorem Dv.deg_single (w : F → ℤ) (n : ℤ) : Dv.deg k (Finsupp.single w n) = n * resDeg k w := by
  unfold Dv.deg
  exact Finsupp.sum_single_index (by simp)

open Classical in
theorem pdiv_deg [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) (g : F) (hg : g ≠ 0) :
    Dv.deg k (pdiv hconic h1 hk g hg) = 0 := by
  have h := (principal_degree_zero hconic h1 hk hg).2
  unfold Dv.deg
  rw [← h]
  rw [Finsupp.sum]
  have hfin := (principal_degree_zero hconic h1 hk hg).1
  rw [finsum_eq_sum_of_support_subset (s := (pdiv hconic h1 hk g hg).support) ]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hwmem : NPlace k w := by
      by_contra hn
      simp [pdiv_apply, hn] at hw
    simp [pdiv_apply, hwmem]
  · intro w hw
    simp only [Function.mem_support] at hw
    rw [finsum_eq_if] at hw
    by_cases hn : NPlace k w
    · rw [if_pos hn] at hw
      simp only [Finset.mem_coe, Finsupp.mem_support_iff, pdiv_apply, if_pos hn]
      exact left_ne_zero_of_mul hw
    · rw [if_neg hn] at hw
      exact absurd rfl hw


theorem pdiv_support [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) (g : F) (hg : g ≠ 0)
    {w : F → ℤ} (hw : w ∈ (pdiv hconic h1 hk g hg).support) : NPlace k w := by
  classical
  by_contra hn
  rw [Finsupp.mem_support_iff, pdiv_apply, if_neg hn] at hw
  exact hw rfl

theorem pdiv_of_nplace [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) (g : F) (hg : g ≠ 0)
    {w : F → ℤ} (hw : NPlace k w) : pdiv hconic h1 hk g hg w = w g := by
  classical
  rw [pdiv_apply, if_pos hw]

/-- The least residue degree of a place. -/
theorem exists_min_deg [CharZero k] (hconic : IsConicField k F) (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) :
    ∃ δ : ℕ, 0 < δ ∧ (∃ w : F → ℤ, NPlace k w ∧ resDeg k w = δ) ∧
      ∀ w : F → ℤ, NPlace k w → δ ≤ resDeg k w := by
  classical
  obtain ⟨w0, hw0⟩ := exists_nplace hconic h1 hk
  have hex : ∃ n : ℕ, ∃ w : F → ℤ, NPlace k w ∧ resDeg k w = n := ⟨_, w0, hw0, rfl⟩
  obtain ⟨w, hw, hwn⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, by rw [← hwn]; exact resDeg_pos hconic h1 hk hw, ⟨w, hw, hwn⟩, fun w' hw' => ?_⟩
  exact Nat.find_min' hex ⟨w', hw', rfl⟩

/-- An effective divisor with a place in its support has degree at least that place's degree. -/
theorem resDeg_le_deg_of_effective [CharZero k] (hconic : IsConicField k F)
    (h1 : Algebra.trdeg k F = 1)
    (hk : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) {E : Dv F}
    (he : ∀ w, NPlace k w → 0 ≤ E w) (hE : ∀ w ∈ E.support, NPlace k w)
    {P : F → ℤ} (hP : NPlace k P) (hEP : 1 ≤ E P) : (resDeg k P : ℤ) ≤ Dv.deg k E := by
  unfold Dv.deg
  rw [Finsupp.sum]
  have hPm : P ∈ E.support := by
    rw [Finsupp.mem_support_iff]; omega
  have hle := Finset.single_le_sum (f := fun w => E w * (resDeg k w : ℤ))
    (fun w hw => mul_nonneg (he w (hE w hw)) (by positivity)) hPm
  have : (resDeg k P : ℤ) ≤ E P * resDeg k P := by
    have : (0 : ℤ) ≤ resDeg k P := by positivity
    nlinarith
  exact this.trans hle

end KLOS.ConicExt

end
