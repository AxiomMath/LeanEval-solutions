module

public import LeanEval.FiveTransitive.LieReeAbs
public import LeanEval.FiveTransitive.LieReeFrob
public import LeanEval.FiveTransitive.LieReeArith
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Data.Fintype.CardEmbedding

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction Subgroup

/-- The number of ordered `k`-tuples of distinct points is `(n)_k`. -/
theorem card_embedding_fin {Ω : Type*} [Fintype Ω] (k : ℕ) :
    Nat.card (Fin k ↪ Ω) = (Fintype.card Ω).descFactorial k := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]

/-- Abstract Ree-type obstruction: a finite group `Γ` with a TI Sylow `3`-subgroup `U` of order
`q³`, `|N(U)| = q³(q-1)`, `|Γ| = q³(q³+1)(q-1)` (`q = 3^f`, `f ≥ 3`), containing a Frobenius
group `K ⋊ K^×` (`φ`, `τ`, `ψ`), has no faithful 3-transitive action of degree `n ≥ 81` with
`(n)_4 ∣ |Γ|`. -/
theorem ree_abstract {Γ Ω K : Type} [Group Γ] [Finite Γ] [Fintype Ω] [DecidableEq Ω]
    [MulAction Γ Ω] [FaithfulSMul Γ Ω] [Field K] [Finite K]
    (f : ℕ) (hf : 3 ≤ f) (hK : Nat.card K = 3 ^ f)
    (hΓ : Nat.card Γ = (3 ^ f) ^ 3 * ((3 ^ f) ^ 3 + 1) * (3 ^ f - 1))
    (U : Subgroup Γ) (hUc : Nat.card U = (3 ^ f) ^ 3)
    (hTI : ∀ g : Γ, g ∉ normalizer (U : Set Γ) → U ⊓ cj g U = ⊥)
    (hB : Nat.card (normalizer (U : Set Γ)) = (3 ^ f) ^ 3 * (3 ^ f - 1))
    (φ : K → Γ) (hφ : ∀ a b, φ (a + b) = φ a * φ b) (hφ1 : ∃ c, φ c ≠ 1)
    (τ : Kˣ →* Γ) (ψ : Kˣ →* Kˣ) (hψ : Function.Injective ψ)
    (hconj : ∀ s c, τ s * φ c * (τ s)⁻¹ = φ ((ψ s : K) * c))
    (h3 : IsMultiplyPretransitive Γ Ω 3) (hn : 81 ≤ Fintype.card Ω)
    (hd : (Fintype.card Ω).descFactorial 4 ∣ Nat.card Γ) : False := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq27 : 27 ≤ 3 ^ f := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have h3q : 3 ∣ 3 ^ f := dvd_pow_self 3 (by omega)
  have hq3 : (3 ^ f) ^ 3 = 3 ^ (3 * f) := by rw [← pow_mul, mul_comm]
  have hUp : IsPGroup 3 U := IsPGroup.of_card (n := 3 * f) (by rw [hUc, hq3])
  have hindex : U.index = ((3 ^ f) ^ 3 + 1) * (3 ^ f - 1) := by
    have := Subgroup.card_mul_index U
    rw [hUc, hΓ] at this
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3 ^ f) ^ 3) (by rw [this]; ring)
  have hUs : ¬ 3 ∣ U.index := by
    rw [hindex]
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
    · have : 3 ∣ (3 ^ f) ^ 3 := dvd_pow h3q (by norm_num)
      omega
    · omega
  have hdΓ : (Fintype.card Ω).descFactorial 4 ∣
      (3 ^ f) ^ 3 * ((3 ^ f) ^ 3 + 1) * (3 ^ f - 1) := hΓ ▸ hd
  have hlt := ree_n_lt hf hn hdΓ
  have h2 : IsMultiplyPretransitive Γ Ω 2 :=
    isMultiplyPretransitive_of_le (n := 3) (by norm_num) (by rw [Nat.card_eq_fintype_card]; omega)
  have hd2 : (Fintype.card Ω).descFactorial 2 = Fintype.card Ω * (Fintype.card Ω - 1) := by
    simp [Nat.descFactorial_succ]; ring
  have hd3 : (Fintype.card Ω).descFactorial 3 =
      Fintype.card Ω * (Fintype.card Ω - 1) * (Fintype.card Ω - 2) := by
    simp [Nat.descFactorial_succ]; ring
  -- step (a): pairs
  have hdiv2 : (Fintype.card Ω).descFactorial 2 ∣ (3 ^ f) ^ 3 * (3 ^ f - 1) := by
    haveI := h2
    haveI : Nonempty (Fin 2 ↪ Ω) :=
      (Nat.card_pos_iff.1 (by rw [card_embedding_fin]; exact Nat.descFactorial_pos.2 (by omega))).1
    have := ti_dvd (E := Fin 2 ↪ Ω) U hUp hUs hTI (by
      rw [card_embedding_fin, hd2, hUc]; exact hlt)
    rwa [card_embedding_fin, hB] at this
  -- step (c): `n ≤ q`
  have hdiv2' : Fintype.card Ω * (Fintype.card Ω - 1) ∣ 3 ^ (3 * f) * (3 ^ f - 1) := by
    rw [← hq3, ← hd2]; exact hdiv2
  have hqpos : 0 < 3 ^ f - 1 := by omega
  have hnq : Fintype.card Ω ≤ 3 ^ f := by
    by_cases h3n : 3 ∣ Fintype.card Ω
    · have hn1 : ¬ 3 ∣ (Fintype.card Ω - 1) := by omega
      have hcop : Nat.Coprime (Fintype.card Ω - 1) (3 ^ (3 * f)) := coprime_three_pow hn1 _
      have : (Fintype.card Ω - 1) ∣ 3 ^ (3 * f) * (3 ^ f - 1) :=
        Dvd.dvd.trans (Dvd.intro_left _ rfl) hdiv2'
      have := Nat.le_of_dvd hqpos (hcop.dvd_of_dvd_mul_left this)
      omega
    · have hcop : Nat.Coprime (Fintype.card Ω) (3 ^ (3 * f)) := coprime_three_pow h3n _
      have : (Fintype.card Ω) ∣ 3 ^ (3 * f) * (3 ^ f - 1) :=
        Dvd.dvd.trans (Dvd.intro _ rfl) hdiv2'
      have := Nat.le_of_dvd hqpos (hcop.dvd_of_dvd_mul_left this)
      omega
  -- step (b): Frobenius subgroup
  have hqn : 3 ^ f ≤ Fintype.card Ω := by
    obtain ⟨c, hc⟩ := hφ1
    have hmove : ∃ y : Ω, φ c • y ≠ y := by
      by_contra hcon
      push Not at hcon
      apply hc
      exact FaithfulSMul.eq_of_smul_eq_smul (M := Γ) (α := Ω) (fun y => by rw [hcon y, one_smul])
    obtain ⟨y, hy⟩ := hmove
    have := ree_frob_orbit (Y := Ω) φ hφ τ ψ hψ hconj y ⟨c, hy⟩
    rwa [hK, Nat.card_eq_fintype_card] at this
  have hnE : Fintype.card Ω = 3 ^ f := le_antisymm hnq hqn
  -- step (d): triples
  have hdiv3 : (Fintype.card Ω).descFactorial 3 ∣ (3 ^ f) ^ 3 * (3 ^ f - 1) := by
    haveI := h3
    haveI : Nonempty (Fin 3 ↪ Ω) :=
      (Nat.card_pos_iff.1 (by rw [card_embedding_fin]; exact Nat.descFactorial_pos.2 (by omega))).1
    have := ti_dvd (E := Fin 3 ↪ Ω) U hUp hUs hTI (by
      rw [card_embedding_fin, hd3, hUc, hnE]
      obtain ⟨r, hr⟩ : ∃ r, 3 ^ f = r + 3 := ⟨3 ^ f - 3, by omega⟩
      rw [hr]
      have e1 : r + 3 - 1 = r + 2 := by omega
      have e2 : r + 3 - 2 = r + 1 := by omega
      rw [e1, e2]
      nlinarith)
    rwa [card_embedding_fin, hB] at this
  rw [hd3, hnE] at hdiv3
  have hdq : (3 ^ f - 2) ∣ (3 ^ f) ^ 2 := by
    have e1 : 3 ^ f * (3 ^ f - 1) * (3 ^ f - 2) = (3 ^ f * (3 ^ f - 1)) * (3 ^ f - 2) := rfl
    have e2 : (3 ^ f) ^ 3 * (3 ^ f - 1) = (3 ^ f * (3 ^ f - 1)) * (3 ^ f) ^ 2 := by ring
    rw [e1, e2] at hdiv3
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3 ^ f * (3 ^ f - 1)) hdiv3
  have h32 : ¬ 3 ∣ (3 ^ f - 2) := by omega
  have hcop : Nat.Coprime (3 ^ f - 2) ((3 ^ f) ^ 2) := by
    rw [← pow_mul]; exact coprime_three_pow h32 _
  have := Nat.Coprime.eq_one_of_dvd hcop hdq
  omega

end CFSG.Applications.LeanEval.FiveTransitive
