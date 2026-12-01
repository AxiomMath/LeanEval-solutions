module

public import LeanEval.AbsoluteProfiniteRigidity.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# `PSL(2, ℤ[ω])` is residually finite (node RF)

Main results: `residuallyFinite_psl` (for any number ring, via the finite congruence quotients
`PSL(2, 𝓞'/n)`) and `residuallyFinite_Γ`. Reference: Bridson–McReynolds–Reid–Spitler, Ann. of Math. 192 (2020).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

open Matrix Polynomial

section General

variable (K : Type) [Field K] [NumberField K]

local notation "𝓞'" => NumberField.RingOfIntegers K

/-- A nonzero element of the ring of integers is not divisible by every nonzero natural number (norm argument). -/
theorem eq_zero_of_forall_natCast_dvd (x : 𝓞') (h : ∀ n : ℕ, n ≠ 0 → (n : 𝓞') ∣ x) : x = 0 := by
  by_contra hx
  have hN : Algebra.norm ℤ x ≠ 0 := by simpa [Algebra.norm_eq_zero_iff] using hx
  set n : ℕ := (Algebra.norm ℤ x).natAbs + 1 with hn
  have h2 : Algebra.norm ℤ (n : 𝓞') ∣ Algebra.norm ℤ x := map_dvd _ (h n (by omega))
  have h3 : (n : 𝓞') = algebraMap ℤ 𝓞' (n : ℤ) := by simp
  rw [h3, Algebra.norm_algebraMap] at h2
  have h4 := Int.natAbs_dvd_natAbs.2 h2
  rw [Int.natAbs_pow] at h4
  have h5 := Nat.le_of_dvd (Int.natAbs_pos.2 hN) h4
  have hd : 0 < Module.finrank ℤ 𝓞' := Module.finrank_pos
  have h6 : n ≤ (Int.natAbs (n : ℤ)) ^ Module.finrank ℤ 𝓞' := by
    simp only [Int.natAbs_natCast]
    exact Nat.le_self_pow hd.ne' n
  omega

variable {K}

/-- Reduction modulo `n`. -/
abbrev redMod (n : ℕ) : 𝓞' →+* 𝓞' ⧸ Ideal.span {(n : 𝓞')} := Ideal.Quotient.mk _

/-- The center of `SL(2, 𝓞')` maps into the center of `SL(2, 𝓞'/n)`. -/
theorem map_center_le (n : ℕ) :
    Subgroup.center (SpecialLinearGroup (Fin 2) 𝓞') ≤
    (Subgroup.center (SpecialLinearGroup (Fin 2) (𝓞' ⧸ Ideal.span {(n : 𝓞')}))).comap
      (SpecialLinearGroup.map (redMod n)) := by
  intro A hA
  rw [Subgroup.mem_comap, SpecialLinearGroup.mem_center_iff]
  obtain ⟨r, hr, hrA⟩ := SpecialLinearGroup.mem_center_iff.1 hA
  refine ⟨redMod n r, by simpa using congrArg (redMod n) hr, ?_⟩
  ext i j
  have := congrFun (congrFun hrA i) j
  have hm : ((SpecialLinearGroup.map (redMod n) A : SpecialLinearGroup (Fin 2)
      (𝓞' ⧸ Ideal.span {(n : 𝓞')})) : Matrix (Fin 2) (Fin 2) _) i j = redMod n (A i j) := rfl
  rw [hm, ← this]
  by_cases hij : i = j <;> simp [hij]

/-- The reduction map `PSL₂(𝓞) → PSL₂(𝓞/n)`. -/
noncomputable def redHom (n : ℕ) :
    ProjectiveSpecialLinearGroup (Fin 2) 𝓞' →*
      ProjectiveSpecialLinearGroup (Fin 2) (𝓞' ⧸ Ideal.span {(n : 𝓞')}) :=
  QuotientGroup.map _ _ (SpecialLinearGroup.map (redMod n)) (map_center_le n)

/-- `PSL(2, 𝓞'/n)` is finite for `n ≠ 0`. -/
theorem finite_psl (n : ℕ) (hn : n ≠ 0) :
    Finite (ProjectiveSpecialLinearGroup (Fin 2) (𝓞' ⧸ Ideal.span {(n : 𝓞')})) := by
  have hI : Ideal.span {(n : 𝓞')} ≠ ⊥ := by simpa using hn
  haveI : Finite (𝓞' ⧸ Ideal.span {(n : 𝓞')}) := Ring.HasFiniteQuotients.finiteQuotient hI
  haveI : Finite (SpecialLinearGroup (Fin 2) (𝓞' ⧸ Ideal.span {(n : 𝓞')})) :=
    Finite.of_injective (β := Matrix (Fin 2) (Fin 2) (𝓞' ⧸ Ideal.span {(n : 𝓞')}))
      (fun A => (A : Matrix (Fin 2) (Fin 2) _)) (fun a b h => Subtype.ext h)
  exact inferInstanceAs (Finite (_ ⧸ _))

/-- `PSL(2, 𝓞')` is residually finite for a number ring `𝓞'` (congruence quotients). -/
theorem residuallyFinite_psl : Group.ResiduallyFinite (ProjectiveSpecialLinearGroup (Fin 2) 𝓞') := by
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  intro g hg
  induction g using QuotientGroup.induction_on with
  | H A =>
  have key : ∀ n : ℕ, n ≠ 0 → redHom n (QuotientGroup.mk A) = 1 := by
    intro n hn
    haveI := finite_psl (K := K) n hn
    have := hg ⟨(redHom n).ker, inferInstance, inferInstance⟩
    exact this
  have hmem : ∀ n : ℕ, n ≠ 0 →
      SpecialLinearGroup.map (redMod n) A ∈
        Subgroup.center (SpecialLinearGroup (Fin 2) (𝓞' ⧸ Ideal.span {(n : 𝓞')})) := by
    intro n hn
    have := key n hn
    simpa [redHom, QuotientGroup.eq_one_iff] using this
  have hd : ∀ n : ℕ, n ≠ 0 → ∀ x : 𝓞', (redMod n x = 0) → (n : 𝓞') ∣ x := by
    intro n hn x hx
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
  have hent : ∀ n : ℕ, n ≠ 0 → (redMod n (A 0 1) = 0 ∧ redMod n (A 1 0) = 0 ∧
      redMod n (A 0 0) = redMod n (A 1 1)) := by
    intro n hn
    obtain ⟨r, -, hr⟩ := SpecialLinearGroup.mem_center_iff.1 (hmem n hn)
    have e : ∀ i j, redMod n (A i j) = (Matrix.scalar (Fin 2) r) i j := by
      intro i j
      have := congrFun (congrFun hr i) j
      simpa using this.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; simp
    · rw [e]; simp
    · rw [e, e]; simp
  have h01 : A 0 1 = 0 := eq_zero_of_forall_natCast_dvd K _ fun n hn => hd n hn _ (hent n hn).1
  have h10 : A 1 0 = 0 := eq_zero_of_forall_natCast_dvd K _ fun n hn => hd n hn _ (hent n hn).2.1
  have h00 : A 0 0 = A 1 1 := by
    have : A 0 0 - A 1 1 = 0 := eq_zero_of_forall_natCast_dvd K _ fun n hn =>
      hd n hn _ (by simpa [sub_eq_zero] using (hent n hn).2.2)
    exact sub_eq_zero.1 this
  have hdet := A.2
  rw [Matrix.det_fin_two, h01, h10, ← h00] at hdet
  rw [QuotientGroup.eq_one_iff]
  refine SpecialLinearGroup.mem_center_iff.2 ⟨A 0 0, ?_, ?_⟩
  · simpa [sq] using (by linear_combination hdet : A 0 0 * A 0 0 = 1)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]

end General

/-- The splitting field of `X² + 3` over `ℚ` is a number field. -/
instance numberField_splittingField :
    NumberField (SplittingField (X ^ 2 + C ((3 : ℕ) : ℚ))) :=
  { to_charZero := inferInstance
    to_finiteDimensional := Polynomial.IsSplittingField.finiteDimensional (SplittingField (X ^ 2 + C ((3 : ℕ) : ℚ))) (X ^ 2 + C ((3 : ℕ) : ℚ)) }

/-- Node RF: `Γ = PSL(2, ℤ[ω])` is residually finite. -/
theorem residuallyFinite_Γ : Group.ResiduallyFinite Γ :=
  residuallyFinite_psl (K := SplittingField (X ^ 2 + C ((3 : ℕ) : ℚ)))

end AbsoluteProfiniteRigidity.Submission
