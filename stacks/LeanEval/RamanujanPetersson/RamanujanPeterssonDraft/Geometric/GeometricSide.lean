module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.Core

set_option maxSynthPendingDepth 3

/-!
# The geometric side: Weil II for `Sym¹⁰` of the `j`-line family

Let `U = A¹ ∖ {0, 1728}` over `F_p` (`p ≥ 5`) and `E → U` the family `ofJ j`. For a prime
`ℓ ≠ p`, `ρ = Sym¹⁰ (T_ℓ E) ⊗ ℚ_ℓ(5)` is a continuous representation of `π₁(U)` with
`det(1 - ρ(Frob_x) t)` the twisted `Sym¹⁰` of `1 - a_x t + q_x t²` (rational, roots of absolute
value `1` by Hasse, independent of `ℓ`): it has the Deligne conclusions. The Grothendieck–Lefschetz
trace formula over `F_{pⁿ}` and Weil II (`Stacks.EtaleCohomology.LAdicSheaf.weightBound`, weights
of `H¹_c ≤ 1`, i.e. `≤ 11` before the twist) give the statement, `M` the eigenvalues on `H¹_c`
and `L` those on `H⁰_c ⊕ H²_c` (after multiplying back by `p⁵`), embedded in `ℂ` by some
`ι : ℚ_ℓ → ℂ`. Owned by the geometric sub-lead.
-/

@[expose] public section

namespace RamanujanPetersson

/-- **Node G (geometric side).** -/
theorem exists_multisets_sum_symTrace_ten (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ L M : Multiset ℂ, (∀ γ ∈ M, ‖γ‖ ≤ (p : ℝ) ^ ((11 : ℝ) / 2)) ∧
      ∀ n, 1 ≤ n →
        ((∑ j : GaloisField p n with j ≠ 0 ∧ j ≠ 1728,
            symTrace 10 (traceFrob (WeierstrassCurve.ofJ j)) (p ^ n) : ℤ) : ℂ) =
          (L.map (· ^ n)).sum - (M.map (· ^ n)).sum := by
  obtain ⟨L, M, hM, h⟩ := exists_multisets_geometric p hp5
  refine ⟨L.map ((p : ℂ) ^ 5 * ·), M.map ((p : ℂ) ^ 5 * ·), ?_, fun n hn => ?_⟩
  · intro γ hγ
    obtain ⟨δ, hδ, rfl⟩ := Multiset.mem_map.1 hγ
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    calc (p : ℝ) ^ 5 * ‖δ‖ ≤ (p : ℝ) ^ 5 * (p : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (hM δ hδ) (pow_nonneg hp0 5)
      _ = (p : ℝ) ^ ((11 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by exact_mod_cast hp.out.pos)]
          norm_num
  · rw [h n hn, Multiset.map_map, Multiset.map_map, mul_sub]
    congr 1 <;>
    · rw [Multiset.sum_map_mul_left.symm.trans (by rfl)]
      simp only [Function.comp_def, mul_pow, ← pow_mul]

end RamanujanPetersson
