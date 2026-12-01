module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeCharacterSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Bridge: the fibre-form bound implies the prime-field character sum bound (BLUEPRINT-CS.md, A2)

If `‖Σ_r ψ(r) χ(1-r) I_χ(r)‖ ≤ 2p` for all nontrivial `χ ψ` over `ZMod p` (`p` odd prime), then
`PrimeFieldCharacterSumBound 2` holds, using `sumS_eq_fibreForm` and `‖ψ(-1)‖ = 1`.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

/-- The fibre-form bound `‖Σ_r ψ(r) χ(1-r) I_χ(r)‖ ≤ 2p` for odd primes `p`. -/
def FibreFormBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ χ ψ : MulChar (ZMod p) ℂ, χ ≠ 1 → ψ ≠ 1 →
    ‖∑ r : ZMod p, ψ r * χ (1 - r) * fibreSum χ r‖ ≤ 2 * p

/-- A multiplicative character takes the value of norm `1` at `-1`. -/
theorem norm_apply_neg_one {K : Type*} [Field K] [Fintype K] (ψ : MulChar K ℂ) :
    ‖ψ (-1)‖ = 1 := by
  have h : ψ (-1) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one h two_ne_zero

theorem primeFieldCharacterSumBound_of_fibreFormBound (h : FibreFormBound) :
    PrimeFieldCharacterSumBound 2 := by
  intro p _ hp χ ψ hχ hψ
  have hring : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [localCharacterSum_eq_sumS, sumS_eq_fibreForm hring χ ψ hχ hψ, norm_mul,
    norm_apply_neg_one, one_mul]
  exact h p hp χ ψ hχ hψ

theorem exists_primeFieldCharacterSumBound_of_fibreFormBound (h : FibreFormBound) :
    ∃ A : ℝ, 2 ≤ A ∧ PrimeFieldCharacterSumBound A :=
  ⟨2, le_rfl, primeFieldCharacterSumBound_of_fibreFormBound h⟩

end DirichletWeylBound.CharSum
