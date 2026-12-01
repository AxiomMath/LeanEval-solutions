module

public import LeanEval.AbsoluteProfiniteRigidity.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# The ring of integers of `ℚ(√-3)` is `ℤ[ω]` (node E1)

Main result: `exists_omega`, with `ω² + ω + 1 = 0` and `{1, ω}` a `ℤ`-basis of `𝓞_{ℚ(√-3)}`.
Used for node FG; see Bridson–McReynolds–Reid–Spitler, Ann. of Math. 192 (2020), where
`PSL(2, ℤ[ω])` is the group of Theorem 7.1.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

open Polynomial

/-- Node E1: the ring of integers of `ℚ(√-3)` has `ℤ`-basis `{1, ω}` with `ω² + ω + 1 = 0`. -/
theorem exists_omega : ∃ ω : RingOfIntegers 3, ω ^ 2 + ω + 1 = 0 ∧
    ∀ x : RingOfIntegers 3, ∃! ab : ℤ × ℤ, x = ab.1 + ab.2 * ω := by
  let f : ℚ[X] := X ^ 2 + C ((3 : ℕ) : ℚ)
  let K := SplittingField f
  have hdeg : (f.map (algebraMap ℚ K)).degree ≠ 0 := by
    rw [degree_map]
    have : f.degree = 2 := by
      simp only [f]
      rw [degree_X_pow_add_C (by norm_num)]; rfl
    rw [this]; norm_num
  obtain ⟨s, hs⟩ := (SplittingField.splits f).exists_eval_eq_zero hdeg
  have hs2 : s ^ 2 + 3 = 0 := by simpa [f] using hs
  set ζ : K := (-1 + s) / 2 with hζ
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hs' : s = 2 * ζ + 1 := by rw [hζ]; field_simp; ring
  have hζ2 : ζ ^ 2 + ζ + 1 = 0 := by
    have : 4 * (ζ ^ 2 + ζ + 1) = 0 := by
      have : s ^ 2 + 3 = 4 * (ζ ^ 2 + ζ + 1) := by rw [hs']; ring
      rw [← this, hs2]
    simpa using this
  have hζ3 : ζ ^ 3 = 1 := by
    have : ζ ^ 3 - 1 = (ζ - 1) * (ζ ^ 2 + ζ + 1) := by ring
    rw [hζ2, mul_zero] at this
    exact sub_eq_zero.mp this
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [h] at hζ2
    norm_num at hζ2
  have hprim : IsPrimitiveRoot ζ 3 := by
    have := orderOf_eq_prime hζ3 hζ1
    exact this ▸ IsPrimitiveRoot.orderOf ζ
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : IsCyclotomicExtension {3} ℚ K := by
    refine ⟨?_, ?_⟩
    · intro n hn _
      rw [Set.mem_singleton_iff] at hn
      exact hn ▸ ⟨ζ, hprim⟩
    · intro x
      have hx : x ∈ Algebra.adjoin ℚ (f.rootSet K) := by
        rw [IsSplittingField.adjoin_rootSet]; trivial
      refine (Algebra.adjoin_le ?_) hx
      intro t ht
      have ht' : t ^ 2 + 3 = 0 := by
        rw [mem_rootSet] at ht
        simpa [f] using ht.2
      have hζmem : ζ ∈ Algebra.adjoin ℚ {b : K | ∃ n ∈ ({3} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} :=
        Algebra.subset_adjoin ⟨3, rfl, by norm_num, hζ3⟩
      have hsmem : s ∈ Algebra.adjoin ℚ {b : K | ∃ n ∈ ({3} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} := by
        rw [hs']
        refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ ?_ hζmem) (Subalgebra.one_mem _)
        simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℚ {b : K | ∃ n ∈ ({3} : Set ℕ), n ≠ 0 ∧ b ^ n = 1}) (2 : ℚ)
      have : (t - s) * (t + s) = 0 := by linear_combination ht' - hs2
      rcases mul_eq_zero.mp this with h | h
      · rw [sub_eq_zero.mp h]; exact hsmem
      · rw [eq_neg_of_add_eq_zero_left h]; exact Subalgebra.neg_mem _ hsmem
  let pb := hprim.integralPowerBasis
  have hdim : pb.dim = 2 := by
    simp [pb, IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime Nat.prime_three]
  let B := pb.basis.reindex (finCongr hdim)
  have hB : ∀ i : Fin 2, B i = pb.gen ^ (i : ℕ) := by
    intro i
    simp [B, pb.basis_eq_pow]
  have hgen : ((pb.gen : NumberField.RingOfIntegers K) : K) = ζ := by
    rw [show pb.gen = hprim.toInteger from hprim.integralPowerBasis_gen]
    exact hprim.coe_toInteger
  refine ⟨pb.gen, ?_, ?_⟩
  · apply Subtype.val_injective
    show ((pb.gen ^ 2 + pb.gen + 1 : NumberField.RingOfIntegers K) : K) = 0
    push_cast
    rw [← hgen] at hζ2; exact hζ2
  · intro x
    have hx : x = (B.repr x 0 : ℤ) • B 0 + (B.repr x 1 : ℤ) • B 1 := by
      conv_lhs => rw [← B.sum_repr x]
      rw [Fin.sum_univ_two]
    have hx' : ∀ a b : ℤ, x = (a : RingOfIntegers 3) + b * pb.gen ↔ x = a • B 0 + b • B 1 := by
      intro a b
      rw [hB, hB]; simp
    refine ⟨(B.repr x 0, B.repr x 1), (hx' _ _).2 hx, ?_⟩
    rintro ⟨a, b⟩ h
    have h' := (hx' a b).1 h
    have hr : B.repr x = a • Finsupp.single 0 1 + b • Finsupp.single 1 1 := by
      rw [h', map_add, map_zsmul, map_zsmul, B.repr_self, B.repr_self]
    have e0 := DFunLike.congr_fun hr 0
    have e1 := DFunLike.congr_fun hr 1
    simp at e0 e1
    ext <;> simp [e0, e1]

end AbsoluteProfiniteRigidity.Submission
