module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCharacterSum
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

local notation "conj" => starRingEnd ℂ

private theorem separated_double_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : α → α → ℂ) (g : β → β → ℂ) :
    (∑ t : α × β, ∑ u : α × β, f t.1 u.1 * g t.2 u.2) =
      (∑ a, ∑ c, f a c) * (∑ b, ∑ d, g b d) := by
  simp only [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_mul_sum]

private theorem separated_double_sum_equiv {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (e : γ ≃ α × β)
    (f : α → α → ℂ) (g : β → β → ℂ) :
    (∑ t, ∑ u, f (e t).1 (e u).1 * g (e t).2 (e u).2) =
      (∑ a, ∑ c, f a c) * (∑ b, ∑ d, g b d) := by
  have hu (t : γ) : (∑ u, f (e t).1 (e u).1 * g (e t).2 (e u).2) =
      ∑ u : α × β, f (e t).1 u.1 * g (e t).2 u.2 :=
    e.sum_comp (fun u => f (e t).1 u.1 * g (e t).2 u.2)
  simp_rw [hu]
  exact (e.sum_comp (fun t : α × β => ∑ u : α × β, f t.1 u.1 * g t.2 u.2)).trans
    (separated_double_sum f g)

/-- CRT multiplicativity of the complete sum, stated with the precise factorization
identities for both characters. The character-factorization construction is separate. -/
theorem localCharacterSum_mul_of_ringEquiv {m n : ℕ} [NeZero m] [NeZero n]
    (e : ZMod (m * n) ≃+* ZMod m × ZMod n) (χ ψ : DirichletCharacter ℂ (m * n))
    (χm ψm : DirichletCharacter ℂ m) (χn ψn : DirichletCharacter ℂ n)
    (hχ : ∀ z, χ z = χm (e z).1 *
      χn (e z).2)
    (hψ : ∀ z, ψ z = ψm (e z).1 *
      ψn (e z).2) :
    localCharacterSum χ ψ = localCharacterSum χm ψm * localCharacterSum χn ψn := by
  let F : ZMod m → ZMod m → ℂ := fun t u =>
    χm t * conj (χm (t + 1)) * conj (χm u) * χm (u + 1) * ψm (u * t - 1)
  let G : ZMod n → ZMod n → ℂ := fun t u =>
    χn t * conj (χn (t + 1)) * conj (χn u) * χn (u + 1) * ψn (u * t - 1)
  have ht (t u : ZMod (m * n)) :
      χ t * conj (χ (t + 1)) * conj (χ u) * χ (u + 1) * ψ (u * t - 1) =
        F (e t).1 (e u).1 * G (e t).2 (e u).2 := by
    rw [hχ t, hχ (t+1), hχ u, hχ (u+1), hψ (u*t-1)]
    simp only [map_add, map_one, map_sub, map_mul, Prod.fst_add, Prod.snd_add,
      Prod.fst_one, Prod.snd_one, Prod.fst_sub, Prod.snd_sub, Prod.fst_mul, Prod.snd_mul]
    dsimp [F,G]
    ring
  calc
    localCharacterSum χ ψ = ∑ t, ∑ u, F (e t).1 (e u).1 * G (e t).2 (e u).2 := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro u _
      exact ht t u
    _ = (∑ a, ∑ c, F a c) * (∑ b, ∑ d, G b d) :=
      separated_double_sum_equiv e.toEquiv F G

/-- Specialization to the canonical Chinese-remainder equivalence. -/
theorem localCharacterSum_mul_of_factors {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : m.Coprime n) (χ ψ : DirichletCharacter ℂ (m * n))
    (χm ψm : DirichletCharacter ℂ m) (χn ψn : DirichletCharacter ℂ n)
    (hχ : ∀ z, χ z = χm (ZMod.chineseRemainder hmn z).1 *
      χn (ZMod.chineseRemainder hmn z).2)
    (hψ : ∀ z, ψ z = ψm (ZMod.chineseRemainder hmn z).1 *
      ψn (ZMod.chineseRemainder hmn z).2) :
    localCharacterSum χ ψ = localCharacterSum χm ψm * localCharacterSum χn ψn :=
  localCharacterSum_mul_of_ringEquiv (ZMod.chineseRemainder hmn) χ ψ χm ψm χn ψn hχ hψ

end DirichletWeylBound
