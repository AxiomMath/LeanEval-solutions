module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.EulerFromCounts
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Main
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.Assembly

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS: the Euler characteristic node (notes/CS-E3.md)

`totalMult_liftedSum_eq_two`: the total multiplicity of the exponential polynomial `n ↦ liftedSum χ
ψ n` is `2`. Reduced to:
* `liftedSum_eq_kummerSum` (elementary): `liftedSum χ ψ n = kummerSum (pyTuple χ ψ) n`;
* `totalMult_kummerSum_eq_two` (**the Euler route**, notes/CS-E3.md §2): for EVERY tuple `cs` of
five characters of
  `𝔽_p^×`, every exponential-polynomial representation of `n ↦ kummerSum cs n` has total
  multiplicity `2`. Its proof assembles Step A (CharSum/Euler/KummerCount.lean), Step B
  (Euler/GaloisInvariance.lean), Step C (Euler/CoverMultiplicativity.lean + Euler/ChiPointCount.lean
  + Euler/KummerCover.lean), Step D (Euler/StepD.lean), and the existence of an
  exponential-polynomial representation for every tuple (trace formula for the Kummer sheaf of `λ`,
  `exists_expPoly_kummerSum`).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CharSum.Assembly

variable {p : ℕ} [Fact p.Prime]

/-- The Petrow–Young lifted sum is the Kummer sum of `pyTuple χ ψ` (expand `fibreSum`, `conj (χ y) =
χ⁻¹ y`,
`liftChar χ⁻¹ = (liftChar χ)⁻¹`, `Finset.sum_product`). -/
theorem liftedSum_eq_kummerSum (χ ψ : MulChar (ZMod p) ℂ) (n : ℕ) :
    liftedSum χ ψ n = kummerSum (pyTuple χ ψ) n := by
  have hc : ∀ (ρ : MulChar (ZMod p) ℂ) (y : GaloisField p n),
      (starRingEnd ℂ) (liftChar ρ n y) = liftChar ρ⁻¹ n y := fun ρ y => by
    classical
    rw [CharSum.conj_apply_inv, liftChar_inv, MulChar.inv_apply']
  unfold liftedSum kummerSum fibreSum
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun r w => liftChar ψ n r * liftChar χ n (1 - r) *
    (liftChar χ n w * (starRingEnd ℂ) (liftChar χ n (w - 1)) *
      (starRingEnd ℂ) (liftChar χ n (r * w - 1))))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.prod_univ_five, unitFactor, pyTuple, hc]
  simp
  ring

/-- **Existence of the exponential polynomial** (trace formula for the rank-one Kummer sheaf of `cs`
on `X'`,
Frobenius over `𝔽_{p^n}` = `n`-th power, Frobenius invertible): `kummerSum cs n = Σ_k c_k a_k^n`,
`a_k ≠ 0`. -/
theorem exists_expPoly_kummerSum (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (cs : Fin 5 → MulChar (ZMod p) ℂ) :
    ∃ (T : Finset ℂ) (m : ℂ → ℂ), (∀ x ∈ T, x ≠ 0) ∧ (∀ x, ∃ z : ℤ, m x = z) ∧
      ∀ n : ℕ, 1 ≤ n → kummerSum cs n = ∑ x ∈ T, m x * x ^ n := by
  obtain ⟨ℓ, _, hℓ, ι, ρ, hρ, -, -, -, htr⟩ := Sheaf.exists_traceData hp cs
  haveI : ∀ i, FiniteDimensional ℚ_[ℓ] (Sheaf.cohH ℓ ρ hρ i) := fun i => Sheaf.finiteDim_cohH hℓ i
  obtain ⟨T, m, -, hT0, hn, -, hmz⟩ := exists_expPoly_of_traces ι (Finset.Icc (0 : ℤ) 4)
    (fun i => (Sheaf.cohH ℓ ρ hρ i : Type 1)) (fun i => Sheaf.frobEquiv i) ∅ (by simp)
  exact ⟨T, m, hT0, hmz, fun n hn1 => by rw [← htr n hn1, hn n]⟩

/-- **Euler characteristic of every Kummer sheaf on `X'` is `2`** (notes/CS-E3.md §2.5, Step D). -/
theorem totalMult_kummerSum_eq_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (cs : Fin 5 → MulChar (ZMod p) ℂ)
    {κ : Type} [Fintype κ] (c a : κ → ℂ) (ha : ∀ k, a k ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → kummerSum cs n = ∑ k, c k * a k ^ n) :
    ∑ k, c k = 2 :=
  totalMult_kummerSum_eq_two_of_exists p hp (exists_expPoly_kummerSum p hp) cs c a ha h

/-- **Euler characteristic** (route notes/CS-E3.md): whenever the lifted sums form an exponential
polynomial
`S_n = Σ_k c_k a_k^n` (`n ≥ 1`, all `a_k ≠ 0`), its total multiplicity `Σ_k c_k` is `2`. -/
theorem totalMult_liftedSum_eq_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ)
    (_hχ : χ ≠ 1) (_hψ : ψ ≠ 1) {κ : Type} [Fintype κ] (c a : κ → ℂ) (ha : ∀ k, a k ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → liftedSum χ ψ n = ∑ k, c k * a k ^ n) :
    ∑ k, c k = 2 :=
  totalMult_kummerSum_eq_two p hp (pyTuple χ ψ) c a ha fun n hn => by
    rw [← liftedSum_eq_kummerSum]; exact h n hn

end DirichletWeylBound.CharSum.Assembly
