module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.W10Basis
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Hecke.Tau
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.EichlerHecke
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.EichlerPeriod

set_option maxSynthPendingDepth 3

/-!
# The Eichler integral of `Δ`

`Δ̃(z) = ∑_{m ≥ 1} τ(m) m⁻¹¹ e^{2πimz}` (`z ∈ ℍ`; defined by the same series on all of `ℂ`,
junk outside `ℍ`), so that `D¹¹ Δ̃ = (2πi)¹¹ Δ`.

* `etilde_add_one`: `Δ̃(z + 1) = Δ̃(z)`.
* `etilde_sub_S` (Bol): `Δ̃(z) - z¹⁰ Δ̃(-1/z)` is a polynomial of degree `≤ 10`. Proof: the 11th
  derivative of `z¹⁰ f(-1/z)` is `z⁻¹² f⁽¹¹⁾(-1/z)` (Bol's identity, induction on the
  number of derivatives), so the 11th derivative of the difference is `(2πi)¹¹(Δ(z) - z⁻¹² Δ(-1/z)) = 0`
  (`ModularForm.discriminant_S_invariant`); a holomorphic function on `ℍ` with vanishing 11th
  derivative is a polynomial of degree `≤ 10`.
* `etilde_hecke`: `Δ̃|T_n^∞ = τ(n) Δ̃`, by `tau_mul_tau`: expanding,
  `∑_{ad=n} d¹⁰ ∑_{b<d} Δ̃((az+b)/d) = ∑_{k} k⁻¹¹ e^{2πikz} ∑_{a | (n,k)} a¹¹ τ(nk/a²)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

/-- **Node B4-5a.** `Δ̃(z + 1) = Δ̃(z)`. -/
theorem etilde_add_one (z : ℂ) : etilde (z + 1) = etilde z := by
  unfold etilde
  refine tsum_congr fun m => ?_
  unfold eterm
  have : 2 * Real.pi * Complex.I * m * (z + 1) =
      2 * Real.pi * Complex.I * m * z + m * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- The polynomial `∑_j a_j X^{10-j}`. -/
def periodPoly (a : ℕ → ℂ) : ℂ[X] := ∑ j ∈ Finset.range 11, C (a j) * X ^ (10 - j)

theorem periodPoly_mem_V10 (a : ℕ → ℂ) : periodPoly a ∈ V10 := by
  simp only [V10, Polynomial.mem_degreeLT]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j hj
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  have : 10 - j ≤ 10 := Nat.sub_le _ _
  exact_mod_cast Nat.lt_succ_of_le this

theorem periodPoly_eval (a : ℕ → ℂ) (z : ℂ) :
    (periodPoly a).eval z = ∑ j ∈ Finset.range 11, a j * z ^ (10 - j) := by
  simp [periodPoly, Polynomial.eval_finset_sum]

theorem periodPoly_coeff (a : ℕ → ℂ) {j : ℕ} (hj : j ≤ 10) : (periodPoly a).coeff (10 - j) = a j := by
  simp only [periodPoly, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b hb hbj
    have : 10 - j ≠ 10 - b := by
      have := Finset.mem_range.mp hb
      omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **Node B4-5b'.** `Δ̃ - Δ̃|S` is a polynomial of degree `≤ 10` on `ℍ`. -/
theorem etilde_sub_S :
    ∃ r : ℂ[X], r ∈ V10 ∧ ∀ z : ℂ, 0 < z.im → etilde z - z ^ 10 * etilde (-1 / z) = r.eval z := by
  obtain ⟨c, _, hc⟩ := etilde_period
  refine ⟨periodPoly (fun j => -(-Complex.I) ^ j * c j), periodPoly_mem_V10 _, fun z hz => ?_⟩
  rw [periodPoly_eval, hc z hz]

end RamanujanPetersson
