module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.SL.All
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Lie type: shared definitions and generic lemmas (node `pw-lie-gen`)

`LieGoodOutside q h F`: P (width `h`) holds for every carrier `d.Group` with `F d.1`, except for a finite
set of indices. Each family node proves `∃ h, LieGoodOutside q h F` for its family `F`.
-/

public section

namespace NikolovSegal.PowerWidth

/-- P with width `h` for the carriers of the indices satisfying `F`, outside a finite set. -/
@[expose] def LieGoodOutside (q h : ℕ) (F : TauCeti.LieTypeIndex → Prop) : Prop :=
  ∃ E : Set TauCeti.LieTypeIndex, E.Finite ∧
    ∀ d : TauCeti.ValidLieTypeIndex, F d.1 → d.1 ∉ E → PowWidthLE d.Group q h

theorem LieGoodOutside.mono {q h h' : ℕ} {F : TauCeti.LieTypeIndex → Prop} (hh : h ≤ h')
    (H : LieGoodOutside q h F) : LieGoodOutside q h' F := by
  obtain ⟨E, hE, H⟩ := H
  exact ⟨E, hE, fun d hd hdE => (H d hd hdE).mono hh⟩

theorem LieGoodOutside.or {q h₁ h₂ : ℕ} {F₁ F₂ : TauCeti.LieTypeIndex → Prop}
    (H₁ : LieGoodOutside q h₁ F₁) (H₂ : LieGoodOutside q h₂ F₂) :
    LieGoodOutside q (max h₁ h₂) (fun i => F₁ i ∨ F₂ i) := by
  obtain ⟨E₁, hE₁, H₁⟩ := H₁
  obtain ⟨E₂, hE₂, H₂⟩ := H₂
  refine ⟨E₁ ∪ E₂, hE₁.union hE₂, fun d hd hdE => ?_⟩
  have h1 : d.1 ∉ E₁ := fun h => hdE (Or.inl h)
  have h2 : d.1 ∉ E₂ := fun h => hdE (Or.inr h)
  rcases hd with hd | hd
  · exact (H₁ d hd h1).mono (le_max_left _ _)
  · exact (H₂ d hd h2).mono (le_max_right _ _)

variable {G : Type*} [Group G]

/-- **Root-scalar lemma.** `x : K → G` additive-to-multiplicative, `t` acts on its image by a scalar
`c ≠ 1`, `t` of order prime to `q`: every `x s` is `a t a⁻¹ t⁻¹` (`a = x (s / (1 - c))`). -/
theorem isPowProd_two_of_scalar {K : Type*} [Field K] {q : ℕ} (x : K → G)
    (hx : ∀ a b, x (a + b) = x a * x b) (t : G) (c : K) (hc : c ≠ 1)
    (htx : ∀ s, t * x s * t⁻¹ = x (c * s)) (ht : Nat.Coprime (orderOf t) q) (s : K) :
    IsPowProd q 2 (x s) := by
  have h0 : x 0 = 1 := by
    have := hx 0 0
    simpa using this
  have hinv : ∀ b, (x b)⁻¹ = x (-b) := fun b => by
    rw [inv_eq_iff_mul_eq_one, ← hx, add_neg_cancel, h0]
  have hsub : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  set s' := s / (1 - c) with hs'
  have e1 : t * (x s')⁻¹ * t⁻¹ = (x (c * s'))⁻¹ := by
    rw [← htx s']; group
  have : x s = x s' * t * (x s')⁻¹ * t⁻¹ := by
    calc x s = x s' * x (-(c * s')) := by
          rw [← hx]; congr 1; rw [hs']; field_simp; ring
      _ = x s' * (t * (x s')⁻¹ * t⁻¹) := by rw [e1, hinv]
      _ = _ := by group
  rw [this]; exact isPowProd_two_conj_mul_inv ht _

/-- A root element in characteristic `p ∤ q` is a `q`-th power. -/
theorem isPowProd_one_of_additive {K : Type*} [Field K] [Finite K] {q : ℕ} (x : K → G)
    (hx : ∀ a b, x (a + b) = x a * x b) (hp : ¬ ringChar K ∣ q) (s : K) : IsPowProd q 1 (x s) := by
  have h0 : x 0 = 1 := by
    have := hx 0 0
    simpa using this
  have hpow : ∀ n : ℕ, x s ^ n = x (n • s) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [pow_succ, ih, ← hx, succ_nsmul]
  have hprime : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  refine isPowProd_one_of_pow_prime_pow (a := 1) hprime hp ?_
  rw [pow_one, hpow]
  have : (ringChar K) • s = 0 := by
    rw [nsmul_eq_mul]; simp
  rw [this, h0]

end NikolovSegal.PowerWidth
