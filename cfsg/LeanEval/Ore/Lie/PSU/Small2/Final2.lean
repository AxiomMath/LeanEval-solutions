module

public import LeanEval.Ore.Lie.PSU.Small2.Assembly2
public import LeanEval.Ore.Lie.PSU.Small2.Dispatch
public import LeanEval.Ore.Lie.PSU.Small.Transfer
public import LeanEval.Ore.Lie.PSU.Small.SigmaNe

/-!
# Small-`q` PSU, piece A: `ore_PSU_small_modScalar`

For `n ≥ 4`, `q < 2n`: every element of `StatedSU n q K` is a commutator of two elements of
`StatedSU n q K` up to a scalar.  (The projective statement follows via `commutatorSet_proj_of_mod_scalar`
in `PSU/Rank.lean`.)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.LeanEval.Ore.SUn.Small2 CFSG.Open

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {n : ℕ}

theorem nonscalar_of_not_mem (g : GL (Fin n) K) (hn : 1 ≤ n)
    (hg : g ∉ StatedScalars (Fin n) K) : ∀ a : K, (g : Matrix (Fin n) (Fin n) K) ≠ a • 1 := by
  haveI : NeZero n := ⟨by omega⟩
  intro a ha
  apply hg
  have h0 : a ≠ 0 := by
    rintro rfl
    have hdet := (Matrix.isUnit_iff_isUnit_det (g : Matrix (Fin n) (Fin n) K)).1 g.isUnit
    rw [ha, zero_smul, Matrix.det_zero] at hdet
    exact not_isUnit_zero hdet
  refine ⟨Units.mk0 a h0, ?_⟩
  ext i j
  rw [ha]
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply, Matrix.diagonal_apply]

theorem conj_nonscalar (P g : GL (Fin n) K)
    (h : ∀ a : K, (g : Matrix (Fin n) (Fin n) K) ≠ a • 1) :
    ∀ a : K, ((P * g * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ≠ a • 1 := by
  intro a ha
  apply h a
  have e : g = P⁻¹ * (P * g * P⁻¹) * P := by group
  have e' := congrArg (fun x : GL (Fin n) K => (x : Matrix (Fin n) (Fin n) K)) e
  simp only [Units.val_mul] at e' ha
  rw [e', ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have e1 : ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (P : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul]; simp
  rw [e1]

/-- transfer to `StatedSU`, modulo scalars, `q ≥ 3` (nonscalar elements only) -/
theorem stated_comm_mod_scalar_ge3 {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) (hn : 1 ≤ n)
    (H : ∀ g ∈ SUn σ n, (∀ a : K, (g : Matrix (Fin n) (Fin n) K) ≠ a • 1) → IsCommIn (SUn σ n) g)
    (g : GL (Fin n) K) (hg : g ∈ StatedSU n q K) :
    ∃ a ∈ StatedSU n q K, ∃ b ∈ StatedSU n q K, ∃ c ∈ StatedScalars (Fin n) K,
      a * b * a⁻¹ * b⁻¹ = g * c := by
  by_cases hsc : g ∈ StatedScalars (Fin n) K
  · exact ⟨1, (StatedSU n q K).one_mem, 1, (StatedSU n q K).one_mem, g⁻¹,
      (StatedScalars (Fin n) K).inv_mem hsc, by simp⟩
  · obtain ⟨P, hP⟩ := SUn.exists_orthonormal σ hσq hσσ hK hq n
    have hgS := (SUn.mem_stated_iff hσq g).1 hg
    have hnsc := conj_nonscalar P g (nonscalar_of_not_mem g hn hsc)
    obtain ⟨a', ha', b', hb', hab⟩ := H _ (SUn.conj_to' P hP hgS) hnsc
    refine ⟨P⁻¹ * a' * P, (SUn.mem_stated_iff hσq _).2 (SUn.conj_from' P hP ha'), P⁻¹ * b' * P,
      (SUn.mem_stated_iff hσq _).2 (SUn.conj_from' P hP hb'), 1, (StatedScalars (Fin n) K).one_mem, ?_⟩
    calc P⁻¹ * a' * P * (P⁻¹ * b' * P) * (P⁻¹ * a' * P)⁻¹ * (P⁻¹ * b' * P)⁻¹
        = P⁻¹ * (a' * b' * a'⁻¹ * b'⁻¹) * P := by group
      _ = g * 1 := by rw [hab]; group

/-- For `n ≥ 4` and `q < 2n`, every element `g` of `SU_n(q)` is, up to a scalar `c`, a commutator `a b a⁻¹ b⁻¹` of two elements of `SU_n(q)`; this is Ore's conjecture for `PSU_n(q)` before passing to the quotient. -/
theorem ore_PSU_small_modScalar (n q : ℕ) (K : Type) [Field K] [Finite K] (hK : Nat.card K = q ^ 2)
    (hn : 4 ≤ n) (hqn : q < 2 * n) (g : GL (Fin n) K) (hg : g ∈ StatedSU n q K) :
    ∃ a ∈ StatedSU n q K, ∃ b ∈ StatedSU n q K, ∃ c ∈ StatedScalars (Fin n) K,
      a * b * a⁻¹ * b⁻¹ = g * c := by
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have h1 : 1 < Nat.card K := Finite.one_lt_card
    have : q ^ 2 ≤ 1 := by
      have : q ≤ 1 := by omega
      calc q ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left this 2
        _ = 1 := by norm_num
    omega
  obtain ⟨σ, hσq, hσσ⟩ := SU3.exists_sigma hK
  obtain ⟨m, hm⟩ := Nat.even_or_odd' n
  rcases hm with h | h
  · obtain rfl : n = m + m := by omega
    have hm2 : 2 ≤ m := by omega
    have hS := leviFactorEven'_small' (σ := σ) hσq hσσ hK hq2 hm2
    have H := fun g hg hnc => even_isCommIn' hσq hσσ hK hq2 hm2 hS g hg hnc
    rcases Nat.lt_or_ge q 3 with h3 | h3
    · exact stated_comm_mod_scalar_two hσq hσσ hK (by omega) H g hg
    · exact stated_comm_mod_scalar_ge3 hσq hσσ hK h3 (by omega) H g hg
  · obtain rfl : n = m + 1 + m := by omega
    have hm2 : 2 ≤ m := by omega
    have hS := leviFactorOdd'_small' (σ := σ) hσq hσσ hK hq2 hm2
    have H := fun g hg hnc => odd_isCommIn' hσq hσσ hK hq2 hm2 hS g hg hnc
    rcases Nat.lt_or_ge q 3 with h3 | h3
    · exact stated_comm_mod_scalar_two hσq hσσ hK (by omega) H g hg
    · exact stated_comm_mod_scalar_ge3 hσq hσσ hK h3 (by omega) H g hg

end CFSG.LeanEval.Ore.SUn.Cell
