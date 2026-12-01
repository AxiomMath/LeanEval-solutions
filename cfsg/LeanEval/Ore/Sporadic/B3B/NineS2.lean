module

public import LeanEval.Ore.Sporadic.B3B.NineF0
public import LeanEval.Ore.Sporadic.B3B.NineF1
public import LeanEval.Ore.Sporadic.B3B.NineF2
public import LeanEval.Ore.Sporadic.B3B.NineF3
public import LeanEval.Ore.Sporadic.B3B.NineSFacts
public import LeanEval.Ore.Sporadic.B3B.H5Nine

/-!
# 9-layer: `s2` — a `3'`-element commuting with an element of order 9 of `S` is `-1`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

theorem negOne_central (d : S) : d * negOne = negOne * d := by
  apply Subtype.ext; apply Units.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, negOne_val]
  simp

theorem s2_aux (rep : S) (Qs : Set S)
    (hsyl2 : ∀ B : S, B * rep = rep * B → Nat.Coprime (orderOf B) 3 →
      ∃ c : S, c * rep = rep * c ∧ c * B * c⁻¹ ∈ Qs)
    (hF : ∀ a B : S, a * rep = rep * a → a * a * a = rep → B ∈ Qs → B ≠ 1 → B * a = a * B → B = negOne) :
    ∀ A B : S, ∀ c₁ : S, c₁ * (A * A * A) * c₁⁻¹ = rep → B * A = A * B →
      Nat.Coprime (orderOf B) 3 → B ≠ 1 → B = negOne := by
  intro A B c₁ hc₁ hcomm hcop hB1
  set A' := c₁ * A * c₁⁻¹ with hA'
  set B' := c₁ * B * c₁⁻¹ with hB'
  have hA'3 : A' * A' * A' = rep := by rw [← hc₁, hA']; group
  have hcomm' : B' * A' = A' * B' := by
    simp only [hA', hB']
    calc c₁ * B * c₁⁻¹ * (c₁ * A * c₁⁻¹) = c₁ * (B * A) * c₁⁻¹ := by group
      _ = c₁ * (A * B) * c₁⁻¹ := by rw [hcomm]
      _ = c₁ * A * c₁⁻¹ * (c₁ * B * c₁⁻¹) := by group
  have hBrep : B' * rep = rep * B' := by
    rw [← hA'3]
    calc B' * (A' * A' * A') = (B' * A') * A' * A' := by group
      _ = A' * B' * A' * A' := by rw [hcomm']
      _ = A' * (B' * A') * A' := by group
      _ = A' * (A' * B') * A' := by rw [hcomm']
      _ = A' * A' * (B' * A') := by group
      _ = A' * A' * (A' * B') := by rw [hcomm']
      _ = A' * A' * A' * B' := by group
  have hord : orderOf B' = orderOf B := by
    have := orderOf_injective (MulAut.conj c₁).toMonoidHom (MulAut.conj c₁).injective B
    simpa [MulAut.conj_apply, hB'] using this
  obtain ⟨c, hcrep, hcB⟩ := hsyl2 B' hBrep (by rw [hord]; exact hcop)
  set A'' := c * A' * c⁻¹ with hA''
  set B'' := c * B' * c⁻¹ with hB''
  have hA''3 : A'' * A'' * A'' = rep := by
    have : A'' * A'' * A'' = c * (A' * A' * A') * c⁻¹ := by rw [hA'']; group
    rw [this, hA'3]
    rw [mul_inv_eq_iff_eq_mul]; exact hcrep
  have hArep : A'' * rep = rep * A'' := by
    rw [← hA''3]; group
  have hB''1 : B'' ≠ 1 := by
    intro h
    apply hB1
    have : B' = c⁻¹ * B'' * c := by rw [hB'']; group
    have hB'1 : B' = 1 := by rw [this, h]; group
    have : B = c₁⁻¹ * B' * c₁ := by rw [hB']; group
    rw [this, hB'1]; group
  have hcomm'' : B'' * A'' = A'' * B'' := by
    simp only [hA'', hB'']
    calc c * B' * c⁻¹ * (c * A' * c⁻¹) = c * (B' * A') * c⁻¹ := by group
      _ = c * (A' * B') * c⁻¹ := by rw [hcomm']
      _ = c * A' * c⁻¹ * (c * B' * c⁻¹) := by group
  have hneg := hF A'' B'' hArep hA''3 hcB hB''1 hcomm''
  have : B = (c * c₁)⁻¹ * B'' * (c * c₁) := by rw [hB'', hB']; group
  rw [this, hneg]
  have e := negOne_central (c * c₁)
  calc (c * c₁)⁻¹ * negOne * (c * c₁) = (c * c₁)⁻¹ * (negOne * (c * c₁)) := by group
    _ = (c * c₁)⁻¹ * ((c * c₁) * negOne) := by rw [e]
    _ = negOne := by group

theorem sfact_s2 (hS : Nat.card S = 3317760) :
    ∀ A B : S, A ^ 9 = 1 → A ^ 3 ≠ 1 → B * A = A * B → Nat.Coprime (orderOf B) 3 → B ≠ 1 →
      B = negOne := by
  intro A B hA9 hA3 hcomm hcop hB1
  have ha3 : (A ^ 3) * (A ^ 3) * (A ^ 3) = 1 := by rw [← pow_add, ← pow_add]; simpa using hA9
  obtain ⟨i, c₁, hc₁⟩ := syl3 hS (A ^ 3) hA3 ha3
  have hc₁' : c₁ * (A * A * A) * c₁⁻¹ = repsSn i.val := by
    rw [← hc₁]; simp only [pow_succ, pow_zero, one_mul]
  fin_cases i
  · exact s2_aux rep0 _ (syl2_rep0 hS) (Fcls0 hS) A B c₁ hc₁' hcomm hcop hB1
  · exact s2_aux rep1 _ (syl2_rep1 hS) (Fcls1 hS) A B c₁ hc₁' hcomm hcop hB1
  · exact s2_aux rep2 _ (syl2_rep2 hS) (Fcls2 hS) A B c₁ hc₁' hcomm hcop hB1
  · exact s2_aux rep3 _ (syl2_rep3 hS) (Fcls3 hS) A B c₁ hc₁' hcomm hcop hB1

/-- all the facts about `S` needed by `H5` -/
theorem sfacts (hS : Nat.card S = 3317760) : SFacts :=
  ⟨sfact_s3 hS, sfact_s1 hS, sfact_s2 hS⟩

end CFSG.LeanEval.Ore.B3B
