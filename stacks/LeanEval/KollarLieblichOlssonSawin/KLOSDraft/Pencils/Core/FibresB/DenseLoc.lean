module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

/-!
# The image of `A_𝔮` in `K` and its maximal ideal, restricted to a subalgebra (helper for `Dense`)

For `ι : A → K` into a field and a prime `𝔮 ⊂ A`, `locSub ι 𝔮` is the subalgebra of fractions
`s / t` with `t ∉ 𝔮`. For a subalgebra `C ≤ locSub ι 𝔮`, `maxIdeal` is `C ∩ 𝔮 A_𝔮`, a prime of `C`
when `ι` is injective.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.FibresB.Dense

variable {k K A : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]
  (ι : A →ₐ[k] K) (𝔮 : Ideal A) [h𝔮 : 𝔮.IsPrime]

theorem one_notMem' : (1 : A) ∉ 𝔮 := (Ideal.ne_top_iff_one 𝔮).1 h𝔮.ne_top

/-- The fractions `s / t` (`t ∉ 𝔮`) in `K`: the image of `A_𝔮`. -/
def locSub : Subalgebra k K where
  carrier := {x | ∃ s t : A, t ∉ 𝔮 ∧ x * ι t = ι s}
  mul_mem' := by
    rintro x y ⟨s, t, ht, hx⟩ ⟨s', t', ht', hy⟩
    refine ⟨s * s', t * t', fun h => (h𝔮.mem_or_mem h).elim ht ht', ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]; ring
  add_mem' := by
    rintro x y ⟨s, t, ht, hx⟩ ⟨s', t', ht', hy⟩
    refine ⟨s * t' + s' * t, t * t', fun h => (h𝔮.mem_or_mem h).elim ht ht', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]; ring
  algebraMap_mem' c := ⟨algebraMap k A c, 1, one_notMem' 𝔮, by simp⟩

theorem mem_locSub {x : K} : x ∈ locSub ι 𝔮 ↔ ∃ s t : A, t ∉ 𝔮 ∧ x * ι t = ι s := Iff.rfl

variable {ι 𝔮}

/-- `C ∩ 𝔮 A_𝔮` for a subalgebra `C ≤ locSub ι 𝔮`. -/
def maxIdeal (C : Subalgebra k K) (hC : C ≤ locSub ι 𝔮) : Ideal C where
  carrier := {c | ∃ s t : A, s ∈ 𝔮 ∧ t ∉ 𝔮 ∧ (c : K) * ι t = ι s}
  zero_mem' := ⟨0, 1, 𝔮.zero_mem, one_notMem' 𝔮, by simp⟩
  add_mem' := by
    rintro x y ⟨s, t, hs, ht, hx⟩ ⟨s', t', hs', ht', hy⟩
    refine ⟨s * t' + s' * t, t * t', 𝔮.add_mem (𝔮.mul_mem_right _ hs) (𝔮.mul_mem_right _ hs'),
      fun h => (h𝔮.mem_or_mem h).elim ht ht', ?_⟩
    simp only [Subalgebra.coe_add, map_add, map_mul, ← hx, ← hy]; ring
  smul_mem' := by
    rintro c x ⟨s, t, hs, ht, hx⟩
    obtain ⟨s', t', ht', hc⟩ := hC c.2
    refine ⟨s' * s, t' * t, 𝔮.mul_mem_left _ hs, fun h => (h𝔮.mem_or_mem h).elim ht' ht, ?_⟩
    simp only [smul_eq_mul, Subalgebra.coe_mul, map_mul, ← hx, ← hc]; ring

theorem mem_maxIdeal {C : Subalgebra k K} {hC : C ≤ locSub ι 𝔮} {c : C} :
    c ∈ maxIdeal C hC ↔ ∃ s t : A, s ∈ 𝔮 ∧ t ∉ 𝔮 ∧ (c : K) * ι t = ι s := Iff.rfl

theorem maxIdeal_isPrime (hι : Function.Injective ι) (C : Subalgebra k K)
    (hC : C ≤ locSub ι 𝔮) : (maxIdeal C hC).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    rintro ⟨s, t, hs, ht, h⟩
    rw [Subalgebra.coe_one, one_mul] at h
    exact ht (hι h ▸ hs)
  · rintro x y ⟨s, t, hs, ht, h⟩
    obtain ⟨s₁, t₁, ht₁, hx⟩ := hC x.2
    obtain ⟨s₂, t₂, ht₂, hy⟩ := hC y.2
    have key : s₁ * s₂ * t = s * (t₁ * t₂) := by
      apply hι
      simp only [map_mul, ← hx, ← hy, ← h, Subalgebra.coe_mul]; ring
    have : s₁ * s₂ * t ∈ 𝔮 := key ▸ 𝔮.mul_mem_right _ hs
    rcases h𝔮.mem_or_mem this with h' | h'
    · rcases h𝔮.mem_or_mem h' with h'' | h''
      · exact Or.inl ⟨s₁, t₁, h'', ht₁, hx⟩
      · exact Or.inr ⟨s₂, t₂, h'', ht₂, hy⟩
    · exact absurd h' ht

/-- An element of `maxIdeal` whose inverse is a fraction is zero. -/
theorem eq_zero_of_mem_maxIdeal (hι : Function.Injective ι) {C : Subalgebra k K}
    {hC : C ≤ locSub ι 𝔮} {c : C} (hc : c ∈ maxIdeal C hC) (hinv : (c : K)⁻¹ ∈ locSub ι 𝔮) :
    c = 0 := by
  by_contra hne
  have hne' : (c : K) ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨s, t, hs, ht, h⟩ := hc
  obtain ⟨s', t', ht', h'⟩ := hinv
  have key : t * t' = s * s' := by
    apply hι
    rw [map_mul, map_mul, ← h, ← h']
    field_simp
  exact (h𝔮.mem_or_mem (key ▸ 𝔮.mul_mem_right _ hs : t * t' ∈ 𝔮)).elim ht ht'

end KLOS.FibresB.Dense

end
