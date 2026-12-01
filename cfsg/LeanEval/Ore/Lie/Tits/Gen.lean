module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Sylow

/-!
# Generic lemmas for the Tits group case analysis
-/

public section

namespace CFSG.LeanEval.Ore.Tits

theorem commSet_conj {G : Type*} [Group G] {x : G} (hx : x ∈ commutatorSet G) (g : G) :
    g * x * g⁻¹ ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.1 hx
  refine mem_commutatorSet_iff.2 ⟨g * a * g⁻¹, g * b * g⁻¹, ?_⟩
  simp only [commutatorElement_def]
  group

theorem commSet_of_conj {G : Type*} [Group G] {x : G} (g : G)
    (h : g * x * g⁻¹ ∈ commutatorSet G) : x ∈ commutatorSet G := by
  have := commSet_conj h g⁻¹
  simpa [mul_assoc] using this

/-- the number of fixed points is a conjugacy invariant -/
theorem card_fixed_conj {α : Type*} (σ τ : Equiv.Perm α) :
    Nat.card {a // (τ * σ * τ⁻¹) a = a} = Nat.card {a // σ a = a} := by
  refine Nat.card_congr (Equiv.subtypeEquiv τ.symm ?_)
  intro a
  show (τ * σ * τ⁻¹) a = a ↔ σ (τ.symm a) = τ.symm a
  rw [show (τ * σ * τ⁻¹) a = τ (σ (τ.symm a)) from rfl]
  constructor
  · intro h
    have := congrArg τ.symm h
    simpa using this
  · intro h
    rw [h]
    simp

/-- a fixed-point free permutation of prime order commuting with `σ` forces `p ∣ |Fix σ|` -/
theorem dvd_card_fixed {α : Type*} [Finite α] (σ τ : Equiv.Perm α) (hc : Commute σ τ) (p : ℕ)
    [Fact p.Prime] (hτ : τ ^ p = 1) (hfree : ∀ a, τ a ≠ a) :
    p ∣ Nat.card {a // σ a = a} := by
  classical
  haveI := Fintype.ofFinite α
  have hmap : ∀ a, σ a = a ↔ σ (τ a) = τ a := fun a => by
    have h1 : σ (τ a) = τ (σ a) := by
      have := congrArg (fun f : Equiv.Perm α => f a) hc.eq
      simpa [Equiv.Perm.mul_apply] using this
    rw [h1]
    exact ⟨fun h => by rw [h], fun h => τ.injective h⟩
  let τ' : Equiv.Perm {a // σ a = a} := τ.subtypePerm (fun a => (hmap a).symm)
  have hτ' : τ' ^ p = 1 := by
    ext ⟨a, ha⟩
    simp only [τ', Equiv.Perm.subtypePerm_pow, hτ]
    rfl
  let f : Function.End {a // σ a = a} := fun a => τ' a
  have hpow : ∀ n : ℕ, f ^ n = ⇑(τ' ^ n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ, ih]; rfl
  have hf : f ^ p ^ 1 = 1 := by
    rw [pow_one, hpow, hτ']
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := p) (n := 1) hf
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨a, ha⟩, h⟩ => hfree a ?_⟩
    have := congrArg Subtype.val h
    simpa [f, τ'] using this
  rw [h0, Nat.modEq_zero_iff_dvd] at hmod
  rwa [Nat.card_eq_fintype_card]

end CFSG.LeanEval.Ore.Tits
