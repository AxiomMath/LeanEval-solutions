module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.SS3.Hasse
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.SS3.Same
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.SS3.Orbit

set_option maxSynthPendingDepth 3

/-!
# Existence of `F_q`-models with Frobenius `[s]` for every supersingular `j` (node L-SS3)

Decomposition of the lower bound `traceCount (±2√q) ≥ (q-1)(p-1)/24`: for every
`j ∈ ssJSetHasse p F̄` there is a nonsingular `(a, b) ∈ F²` with `j(a, b) = j` and
`traceFrob = 2s` (`s² = q`).
-/

@[expose] public section

namespace RamanujanPetersson.SS3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Every `j` is the `j`-invariant of a nonsingular short curve (characteristic `≠ 2, 3`). -/
theorem exists_model_of_j (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (j : F) :
    ∃ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ jShort x.1 x.2 = j := by
  have n27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h3
  have n4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have n1728 : (1728 : F) ≠ 0 := by
    have : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have n108 : (108 : F) ≠ 0 := by
    have : (108 : F) = 2 ^ 2 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  by_cases hj0 : j = 0
  · refine ⟨(0, 1), by simpa using n27, ?_⟩
    simp [jShort, hj0]
  by_cases hj1 : j = 1728
  · refine ⟨(1, 0), by simpa using n4, ?_⟩
    simp only [jShort, hj1]
    rw [div_eq_iff (by simpa using n4)]
    norm_num
  have hd : (1728 : F) - j ≠ 0 := sub_ne_zero.2 (Ne.symm hj1)
  have hD : 4 * (3 * j * (1728 - j)) ^ 3 + 27 * (2 * j * (1728 - j) ^ 2) ^ 2 =
      108 * 1728 * (j ^ 2 * (1728 - j) ^ 3) := by ring
  refine ⟨(3 * j * (1728 - j), 2 * j * (1728 - j) ^ 2), ?_, ?_⟩
  · simp only
    rw [hD]
    exact mul_ne_zero (mul_ne_zero n108 n1728)
      (mul_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hd))
  · simp only [jShort]
    rw [hD]
    have : (108 : F) * 1728 * (j ^ 2 * (1728 - j) ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero n108 n1728) (mul_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hd))
    rw [div_eq_iff this]
    ring

/-- **(E)** `j` supersingular (Hasse) ⇒ `p ∣ a_E`. -/
theorem dvd_trace_of_jShort_mem (p n : ℕ) [hp : Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n) (hn : 1 ≤ n) (hp2 : p ≠ 2) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] [CharP K p] [DecidableEq K]
    (hj : jShort (algebraMap F K a) (algebraMap F K b) ∈ RamanujanPetersson.supersingularJ p K) :
    (p : ℤ) ∣ traceFrob (shortW a b) := by
  have hp2' : p ≠ 2 := hp2
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff F p 2).1 h20))
  have hfi : Function.Injective (algebraMap F K) := (algebraMap F K).injective
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff (algebraMap F K) hfi).2 h2
    rwa [map_ofNat (algebraMap F K) 2] at this
  have hxK : 4 * algebraMap F K a ^ 3 + 27 * algebraMap F K b ^ 2 ≠ 0 := by
    have := (map_ne_zero_iff (algebraMap F K) hfi).2 h
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat (algebraMap F K) 4,
      map_ofNat (algebraMap F K) 27] at this
  haveI hell : (shortW (algebraMap F K a) (algebraMap F K b)).IsElliptic :=
    shortW_isElliptic h2K _ _ hxK
  have hh := hj (shortW (algebraMap F K a) (algebraMap F K b)) (by rw [shortW_j])
  rw [hasse_shortW_eq] at hh
  have h4 : (4 : K) ^ ((p - 1) / 2) ≠ 0 := pow_ne_zero _ (by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2K)
  have hK := (mul_eq_zero.1 hh).resolve_left h4
  have e : (Polynomial.X ^ 3 + Polynomial.C (algebraMap F K a) * Polynomial.X +
      Polynomial.C (algebraMap F K b)) ^ ((p - 1) / 2) =
      ((Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^ ((p - 1) / 2)).map
        (algebraMap F K) := by
    simp [Polynomial.map_pow]
  rw [e, Polynomial.coeff_map] at hK
  have hH : ((Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^ ((p - 1) / 2)).coeff
      (p - 1) = 0 := hfi (by simpa using hK)
  have hodd : Odd (Fintype.card F) := by
    rw [hcard]; exact (hp.out.odd_of_ne_two hp2).pow
  have hA := Ell.traceFrob_cast_eq_coeff hodd a b h
  rw [coeff_q_eq_pow p n hcard hp2 a b, hH, zero_pow (by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp)] at hA
  exact (CharP.intCast_eq_zero_iff F p _).1 hA

end RamanujanPetersson.SS3
