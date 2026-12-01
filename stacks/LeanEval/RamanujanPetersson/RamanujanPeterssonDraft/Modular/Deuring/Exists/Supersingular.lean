module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.SS.Even
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.SS.Odd

set_option maxSynthPendingDepth 3

/-!
# Nodes L10-SS0, L10-SS1: lower bounds for the supersingular traces `t = 0` and `t² = q`

Inputs of node C's lower-bound squeeze (agreed with opus-M-C); proved from the nodes of
`blueprint/L10-SS.md` (`Exists/SS/`). Routes:
* `t = 0`, `n` odd: CM curves for the ideal classes of the orders `O ⊇ ℤ[√-p]` maximal at `p`,
  reduced at the ramified prime: `√-p` becomes purely inseparable of degree `p`, so `j ∈ F_p`, and a
  twist gives Frobenius² `= -p`; distinctness over `F_q` via kernel ideals prime to `p`.
* `n` even (`t = 0`, `t = ±√q`): `K = ℚ(i)`, `ℚ(√-3)`; explicit `j = 1728`, `j = 0` curves and their
  quartic / sextic twists, Frobenius from `π_{p²} = -p`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- `t² = pⁿ` forces `n` even. -/
theorem even_of_sq_eq_pow (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (t : ℤ) (ht : t ^ 2 = (p : ℤ) ^ n) :
    Even n := by
  have hN : t.natAbs ^ 2 = p ^ n := by
    have := congrArg Int.natAbs ht
    rwa [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at this
  have ht0 : t.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hN
    exact pow_ne_zero n hp.out.ne_zero hN.symm
  have h := congrArg (padicValNat p) hN
  rw [padicValNat.pow, padicValNat.prime_pow] at h
  exact ⟨padicValNat p t.natAbs, by omega⟩

/-- **Node L10-SS0** (`t = 0`). -/
theorem traceCount_zero_ge (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n) ≤ (traceCount (GaloisField p n) 0 : ℚ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · rw [← two_mul]
    exact traceCount_zero_ge_even p hp5 m (by omega)
  · exact traceCount_zero_ge_odd p hp5 n hodd

/-- **Node L10-SS1** (`t² = q`). -/
theorem traceCount_ge_of_sq_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (ht : t ^ 2 = (p : ℤ) ^ n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) ≤
      (traceCount (GaloisField p n) t : ℚ) := by
  obtain ⟨m, rfl⟩ := even_of_sq_eq_pow p n t ht
  rw [← two_mul] at ht ⊢
  exact traceCount_ge_of_sq_eq_even p hp5 m (by omega) t ht

end RamanujanPetersson
