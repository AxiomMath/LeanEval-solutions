module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Mono
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs

/-!
# T1: small groups (NS12 Prop. 4.14) and `2`-quasirandomness

For `|S| < N₀` take `ε` so small that a set of density `≥ 1 - ε` is everything; then
`TwistedCoverQS` (the Nikolov–Segal development, proved: `Quasisimple.twistedCoverQS_of_classification`) gives the
whole of `S`, i.e. `λ = 1`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Small`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Prop. 4.14.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

/-- A perfect group is `2`-quasirandom: its `0`- and `1`-dimensional complex representations
are trivial (`GL₁(ℂ)` is abelian). -/
theorem isQuasirandom_two {S : Type u} [Group S] (hS : commutator S = ⊤) : IsQuasirandom S 2 := by
  intro n hn ρ
  interval_cases n
  · refine MonoidHom.ext fun g => ?_
    ext i
    exact i.elim0
  · have hcomm : ∀ a b : GL (Fin 1) ℂ, a * b = b * a := fun a b => by
      ext i j
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact mul_comm _ _
    have h : (⊤ : Subgroup S).map ρ = ⊥ := by
      rw [← hS, commutator_def, Subgroup.map_commutator]
      refine le_bot_iff.1 (Subgroup.commutator_le.2 ?_)
      intro a _ b _
      rw [commutatorElement_eq_one_iff_mul_comm.2 (hcomm a b)]
      exact Subgroup.one_mem _
    refine MonoidHom.ext fun g => ?_
    have : ρ g ∈ (⊤ : Subgroup S).map ρ := ⟨g, trivial, rfl⟩
    rw [h] at this
    simpa using this

/-- **NS12 Prop. 4.14** (with `TwistedCoverQS` in place of the commutator-width argument). -/
theorem robust_small (hTC : TwistedCoverQS.{u}) (N₀ : ℕ) : ∃ D : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S → Nat.card S ≤ N₀ →
      Robust (⊤ : Subgroup (MulAut S)) D ε 1 := by
  obtain ⟨D, hD⟩ := hTC
  set K : ℕ := (N₀ * N₀) ^ D with hK
  refine ⟨D, 1 / (2 * ((K : ℝ) + 1)), by positivity, fun S _ _ hS hN α β _ _ X hX => ?_⟩
  have hM : Nat.card (Fin D → S × S) = (Nat.card S * Nat.card S) ^ D := by
    rw [Nat.card_fun, Nat.card_prod]; simp
  have hMK : Nat.card (Fin D → S × S) ≤ K := by
    rw [hM]; exact Nat.pow_le_pow_left (Nat.mul_le_mul hN hN) D
  have hMpos : 0 < Nat.card (Fin D → S × S) := Nat.card_pos
  have hXuniv : X = Set.univ := by
    by_contra hne
    have hlt : Nat.card X < Nat.card (Fin D → S × S) := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
      exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.2 hne)
    have h1 : (Nat.card X : ℝ) + 1 ≤ Nat.card (Fin D → S × S) := by exact_mod_cast hlt
    set M : ℝ := (Nat.card (Fin D → S × S) : ℝ) with hMdef
    have hMK' : M ≤ K := by rw [hMdef]; exact_mod_cast hMK
    have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hMpos
    have hKpos : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have : (1 - 1 / (2 * ((K : ℝ) + 1))) * M ≤ M - 1 := hX.trans (by linarith)
    have h2 : M / (2 * ((K : ℝ) + 1)) ≥ 1 := by
      have : M / (2 * ((K : ℝ) + 1)) = M * (1 / (2 * ((K : ℝ) + 1))) := by ring
      nlinarith
    rw [ge_iff_le, le_div_iff₀ (by positivity)] at h2
    nlinarith
  subst hXuniv
  have hsurj : twistProd α β '' Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨x, y, hxy⟩ := hD S hS α β g
    exact ⟨fun i => (x i, y i), trivial, hxy.symm⟩
  rw [hsurj, Nat.card_coe_set_eq, Set.ncard_univ]
  simp

end NikolovSegal.KeyThm.T1
