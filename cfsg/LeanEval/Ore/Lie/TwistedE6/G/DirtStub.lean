module

public import LeanEval.Ore.Lie.TwistedE6.G.Inst

/-!
# ²E₆ item I2: avoidance counts and dirt (STUBS; to be replaced by `-2e6-dirt`)

Counts from `tasks/2e6.md`: only adjacent pairs `(j, j+1)` give dirt; `bad 0 1 = 1`,
`bad 1 2 ≤ q + 1`, `bad 2 3 = 1`; pairs with `k < j` get the trivial bound.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

@[expose] def badE6 (θ : k →+* k) : Fin (Tag.rank .F4) → Fin (Tag.rank .F4) → ℕ :=
  fun j k' =>
    if k'.val = j.val + 1 then
      (if j.val = 1 then Nat.card (fixedFieldE6 θ) + 1 else 1)
    else if j.val < k'.val then 0 else Nat.card (Apar θ j)

/-- threshold on `|F_q|` -/
@[expose] def q0E6 : ℕ := 5

/-- **Item I2: numerics** (`3 + Σ_{k>j} bad j k < |A j|`). -/
theorem e6t_hK (hq : q0E6 ≤ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) :
    ∀ j : Fin (Tag.rank .F4), 3 + ∑ k' ∈ Finset.univ.filter (fun k' : Fin (Tag.rank .F4) => j.val < k'.val),
      (e6tCore hθ (badE6 θ)).bad j k' < Nat.card (Apar θ j) := by
  intro j
  have hq5 : 5 ≤ Nat.card (fixedFieldE6 θ) := hq
  set q := Nat.card (fixedFieldE6 θ) with hqdef
  have hb : (e6tCore hθ (badE6 θ)).bad = badE6 θ := rfl
  rw [hb, Finset.sum_filter]
  erw [Fin.sum_univ_four]
  have hq2 : 25 ≤ q ^ 2 := by nlinarith
  have hqs : Nat.card {x // θ x = x} = q := rfl
  fin_cases j
  · simp only [badE6]
    change _ < Nat.card k
    rw [hcard]
    norm_num [hqs]
    omega
  · simp only [badE6]
    change _ < Nat.card k
    rw [hcard]
    norm_num [hqs]
    nlinarith
  · simp only [badE6]
    change _ < q
    norm_num [hqs]
    omega
  · simp only [badE6]
    change _ < q
    norm_num [hqs]
    omega

end CFSG.LeanEval.Ore.TwistedE6Core
