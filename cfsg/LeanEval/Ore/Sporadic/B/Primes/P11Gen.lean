module

public import LeanEval.Ore.Sporadic.B.Primes.P11

/-!
# B-P, `p = 11`: the covering piece from a generating tuple

Coxeter `A₄` generators of an `S₅` centralising an element of order 11 give `S₅ ↪ C_B(y)` and the
covering lemma `B11_cover'`.
-/

public section

namespace CFSG.LeanEval.Ore

open Equiv CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Dickson.BMRows
  CFSG.Permutation.SymmetricCoxeter

/-- Coxeter-`A₄` generators `x₀..x₃` of an `S₅` centralising an element `y` of order 11
(`ElevenSymParts` without the rank fields). -/
structure Sym5Parts (y x0 x1 x2 x3 : B) : Prop where
  y_pow : y ^ 11 = 1
  y_ne : y ≠ 1
  sq₀ : x0 * x0 = 1
  sq₁ : x1 * x1 = 1
  sq₂ : x2 * x2 = 1
  sq₃ : x3 * x3 = 1
  br₀ : x0 * x1 * x0 = x1 * x0 * x1
  br₁ : x1 * x2 * x1 = x2 * x1 * x2
  br₂ : x2 * x3 * x2 = x3 * x2 * x3
  c₀₂ : x0 * x2 = x2 * x0
  c₀₃ : x0 * x3 = x3 * x0
  c₁₃ : x1 * x3 = x3 * x1
  y₀ : x0 * y = y * x0
  y₁ : x1 * y = y * x1
  y₂ : x2 * y = y * x2
  y₃ : x3 * y = y * x3
  ne₀₂ : x0 * x2 ≠ 1

/-- `S₅ ↪ C_B(y)` with Coxeter generators `ψ (s_i) = x_i`. -/
theorem exists_sym5_gens' {y x0 x1 x2 x3 : B} (P : Sym5Parts y x0 x1 x2 x3) :
    ∃ ψ : Perm (Fin 5) →* B, Function.Injective ψ ∧ (∀ σ, ψ σ * y = y * ψ σ) ∧
      ψ (swap 0 1) = x0 ∧ ψ (swap 1 2) = x1 ∧ ψ (swap 2 3) = x2 ∧
      ψ (swap 3 4) = x3 := by
  let x : ℕ → B := fun i =>
    if i = 0 then x0 else if i = 1 then x1 else if i = 2 then x2
    else if i = 3 then x3 else 1
  have hx : IsCoxeterA 4 x := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
    · interval_cases i
      · exact P.sq₀
      · exact P.sq₁
      · exact P.sq₂
      · exact P.sq₃
    · have hi3 : i < 3 := by omega
      interval_cases i
      · exact P.br₀
      · exact P.br₁
      · exact P.br₂
    · have hi2 : i < 2 := by omega
      interval_cases i
      · have hj2 : 2 ≤ j := by omega
        interval_cases j
        · exact P.c₀₂
        · exact P.c₀₃
      · obtain rfl : j = 3 := by omega
        exact P.c₁₃
  have hxy : ∀ i < 4, x i * y = y * x i := by
    intro i hi
    interval_cases i
    · exact P.y₀
    · exact P.y₁
    · exact P.y₂
    · exact P.y₃
  obtain ⟨ψ, hψ⟩ := exists_hom_perm 4 x hx
  have hs : ∀ i, (hi : i < 4) → ψ (swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) = x i := fun i hi => by
    have := hψ i hi
    rwa [adjSwap_of_lt hi] at this
  have h0 := hs 0 (by norm_num)
  have h1 := hs 1 (by norm_num)
  have h2 := hs 2 (by norm_num)
  have h3 := hs 3 (by norm_num)
  have hle : Subgroup.closure (adjSwap 4 '' Set.Iio 4) ≤
      (Subgroup.centralizer ({y} : Set B)).comap ψ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, hψ i hi]
    exact hxy i hi
  have hgen : ∀ σ, ψ σ * y = y * ψ σ := by
    intro σ
    have hσ : σ ∈ (Subgroup.centralizer ({y} : Set B)).comap ψ := by
      apply hle
      rw [closure_adjSwap]
      exact Subgroup.mem_top σ
    exact (Subgroup.mem_centralizer_singleton_iff (G := B)).1 (Subgroup.mem_comap.1 hσ)
  have h02 : ψ (swap 0 1 * swap 2 3) = x0 * x2 := by
    rw [map_mul]; exact congrArg₂ _ h0 h2
  refine ⟨ψ, injective_of_map_ne_one ψ ?_, hgen, h0, h1, h2, h3⟩
  rw [h02]
  exact P.ne₀₂

/-- Piece B-P, `p = 11`: hypothesis 2 of `L0′` for `T 11 = {y}`. Inputs: `n` with
`n y n⁻¹ = y²` centralising `x₀ x₁ x₂ x₃ = x0, 5, 6, 2`, and two commutator
witnesses `y x₀`, `y x₀ x₁ x₂`. -/
theorem B11_cover' {y x0 x1 x2 x3 : B} (P : Sym5Parts y x0 x1 x2 x3) (n : B) (hn : n * y * n⁻¹ = y ^ 2)
    (hn0 : n * x0 = x0 * n) (hn1 : n * x1 = x1 * n)
    (hn2 : n * x2 = x2 * n) (hn3 : n * x3 = x3 * n)
    (w1 : y * x0 ∈ commutatorSet B)
    (w2 : y * (x0 * x1 * x2) ∈ commutatorSet B) :
    (∀ s : B, orderOf s = 11 → IsConj y s) ∧
    ∀ g ∈ Subgroup.centralizer ({y} : Set B), y ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 11 → ¬ q ∣ orderOf g) → g ∈ commutatorSet B := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨ψ, hψ, hyψ, h0, h1, h2, h3⟩ := exists_sym5_gens' P
  have hy : orderOf y = 11 := orderOf_eq_prime P.y_pow P.y_ne
  have hnψ : ∀ σ, n * ψ σ = ψ σ * n := by
    have hle : Subgroup.closure (adjSwap 4 '' Set.Iio 4) ≤ (Subgroup.centralizer {n}).comap ψ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
      have hi4 : i < 4 := hi
      interval_cases i
      · rw [adjSwap_of_lt (by norm_num)]
        show ψ (swap 0 1) * n = n * ψ (swap 0 1)
        rw [h0]; exact hn0.symm
      · rw [adjSwap_of_lt (by norm_num)]
        show ψ (swap 1 2) * n = n * ψ (swap 1 2)
        rw [h1]; exact hn1.symm
      · rw [adjSwap_of_lt (by norm_num)]
        show ψ (swap 2 3) * n = n * ψ (swap 2 3)
        rw [h2]; exact hn2.symm
      · rw [adjSwap_of_lt (by norm_num)]
        show ψ (swap 3 4) * n = n * ψ (swap 3 4)
        rw [h3]; exact hn3.symm
    intro σ
    have hσ : σ ∈ (Subgroup.centralizer {n}).comap ψ := by
      apply hle; rw [closure_adjSwap]; exact Subgroup.mem_top σ
    exact (Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_comap.1 hσ)).symm
  refine ⟨fun s hs => ?_, fun g hg hyg hodd => ?_⟩
  · obtain ⟨m, hm, hc⟩ := exists_conj_pow_mem (p := 11) (by norm_num) (by rw [card_B]; decide +kernel)
      (by rw [card_B]; decide +kernel) hy hn [1] (by decide) hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    simpa using hc
  · refine sym5_hodd (n := n) hy hψ hyψ (CFSG.HardMathSupport.Dickson.BMRows.card_centralizer_eleven_B_eq _ hy)
      hn hnψ ?_ ?_ hg hyg hodd
    · rw [h0]; exact w1
    · have : ψ c4 = x0 * x1 * x2 := by
        rw [show c4 = swap 0 1 * swap 1 2 * swap 2 3 from rfl, map_mul, map_mul, h0, h1, h2]
      rw [this]; exact w2

end CFSG.LeanEval.Ore
