module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Gen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Abelian
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Diag
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Cart
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Cases

/-!
# O'Nan–Scott-lite: the class count of primitive maximal subgroups of `Alt n` / `Sym n`
-/

@[expose] public section

namespace NikolovSegal.MS.ONS

open Equiv

lemma factorial_aux {n : ℕ} (hn : 5 ≤ n) : 2 * (n + 1) ≤ n.factorial ∧ n * n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    obtain ⟨h1, h2⟩ := ih
    constructor <;> nlinarith

lemma count_arith (c n : ℕ) (hn : 5 ≤ n) :
    n.factorial ^ c + 1 + n.factorial ^ c * (2 * (n + 1)) + n * n ≤ n.factorial ^ (c + 3) := by
  obtain ⟨h1, h2⟩ := factorial_aux hn
  have h120 : 120 ≤ n.factorial := by
    have := Nat.factorial_le hn
    simpa [Nat.factorial] using this
  set a := n.factorial
  have hp : 1 ≤ a ^ c := Nat.one_le_pow _ _ (by omega)
  have h3 : a ^ c * (2 + 2 * (n + 1) + n * n) ≤ a ^ c * (3 * a) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : a ^ c * (3 * a) ≤ a ^ (c + 3) := by
    rw [pow_add]
    have : 3 * a ≤ a ^ 3 := by
      have e : a ^ 3 = a * (a * a) := by ring
      have : 3 ≤ a * a := by nlinarith
      rw [e]; nlinarith
    exact Nat.mul_le_mul_left _ this
  have h5 : n * n ≤ a ^ c * (n * n) := Nat.le_mul_of_pos_left _ hp
  nlinarith

/-- **Main count.**  The primitive maximal subgroups of `H` (`Alt n ≤ H`) not containing `Alt n`
lie in at most `(n!)^C` conjugacy classes of `Perm (Fin n)`.  Assembly of `primMax_subset` with
the four family counts (`(n!)^c + 1 + (n!)^c·2(n+1) + n² ≤ (n!)^{c+3}` for `n ≥ 5`). -/
theorem primMax_class_count (hgen : NikolovSegal.BoundedGenSimple.{0}) :
    ∃ C : ℕ, ∀ n : ℕ, 5 ≤ n → ∀ H : Subgroup (Perm (Fin n)), alternatingGroup (Fin n) ≤ H →
      ∃ R : Set (Subgroup (Perm (Fin n))), Nat.card R ≤ n.factorial ^ C ∧
        HasClassReps (PrimMax n H) R := by
  obtain ⟨c, hc⟩ := hgen
  refine ⟨c + 3, fun n hn H hAH => ?_⟩
  obtain ⟨R1, h1, hR1⟩ := hasClassReps_famGen hn c hAH
  obtain ⟨R2, h2, hR2⟩ := hasClassReps_famAb hn hAH
  obtain ⟨R3, h3, hR3⟩ := hasClassReps_famDR hc hn hAH
  obtain ⟨R4, h4, hR4⟩ := hasClassReps_famCart hn hAH
  refine ⟨R1 ∪ R2 ∪ R3 ∪ R4, ?_, ?_⟩
  · refine le_trans ?_ (count_arith c n hn)
    simp only [Nat.card_coe_set_eq] at *
    have := Set.ncard_union_le (R1 ∪ R2 ∪ R3) R4
    have := Set.ncard_union_le (R1 ∪ R2) R3
    have := Set.ncard_union_le R1 R2
    omega
  · intro M hM
    have := primMax_subset hc hn H hM
    simp only [Set.mem_union] at this
    rcases this with ((h | h) | h) | h
    · obtain ⟨r, hr, g, hg⟩ := hR1 M h; exact ⟨r, by simp [hr], g, hg⟩
    · obtain ⟨r, hr, g, hg⟩ := hR2 M h; exact ⟨r, by simp [hr], g, hg⟩
    · obtain ⟨r, hr, g, hg⟩ := hR3 M h; exact ⟨r, by simp [hr], g, hg⟩
    · obtain ⟨r, hr, g, hg⟩ := hR4 M h; exact ⟨r, by simp [hr], g, hg⟩

end NikolovSegal.MS.ONS
