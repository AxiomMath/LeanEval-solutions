module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ImageDimAmple.Wiring

set_option maxSynthPendingDepth 3

/-!
# Two algebraically independent ratios (field-theoretic part of Ji 2.12, `n ≥ 3`)

If `K` is generated as a fraction field by `ρ_j` (`K = Frac k[ρ]`) with `trdeg k K ≥ 3`, and
`c_j ∈ k`, then, for a suitable `p` with `ρ_p ≠ c_p`, the quotients
`(ρ_j - c_j)/(ρ_p - c_p)` contain two algebraically independent elements.
-/

@[expose] public noncomputable section

namespace KLOS.Ji.Tan

open MvPolynomial

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]

theorem aeval_mem_subalgebra (ρ : ι → K) (B : Subalgebra k K) (hρ : ∀ j, ρ j ∈ B)
    (p : MvPolynomial ι k) : aeval ρ p ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact B.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hρ j)

theorem isAlgebraic_of_frac (ρ : ι → K) (B : Subalgebra k K) (hρ : ∀ j, ρ j ∈ B)
    (κ : K) (p q : MvPolynomial ι k) (hq : aeval ρ q ≠ 0) (h : κ * aeval ρ q = aeval ρ p) :
    IsAlgebraic B κ := by
  refine ⟨Polynomial.C ⟨aeval ρ q, aeval_mem_subalgebra ρ B hρ q⟩ * Polynomial.X
    - Polynomial.C ⟨aeval ρ p, aeval_mem_subalgebra ρ B hρ p⟩, ?_, ?_⟩
  · intro h0
    have := congrArg (fun P => Polynomial.coeff P 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simp at this
    exact hq (congrArg Subtype.val this)
  · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul]
    rw [mul_comm]
    exact sub_eq_zero.2 h

theorem exists_two_algIndep_ratios (ρ : ι → K) (c : ι → k)
    (hfrac : ∀ κ : K, ∃ p q : MvPolynomial ι k, aeval ρ q ≠ 0 ∧ κ * aeval ρ q = aeval ρ p)
    (h3 : (3 : Cardinal) ≤ Algebra.trdeg k K) :
    ∃ p, ρ p - algebraMap k K (c p) ≠ 0 ∧ ∃ z : Fin 2 → K,
      (∀ i, ∃ j, z i = (ρ j - algebraMap k K (c j)) / (ρ p - algebraMap k K (c p))) ∧
      AlgebraicIndependent k z := by
  by_cases hex : ∃ p, ρ p - algebraMap k K (c p) ≠ 0
  · obtain ⟨p, hp⟩ := hex
    set w := ρ p - algebraMap k K (c p) with hw
    set u : ι → K := fun j => (ρ j - algebraMap k K (c j)) / w with hu
    set S : Set K := insert w (Set.range u) with hS
    have hρA : ∀ j, ρ j ∈ Algebra.adjoin k S := fun j => by
      have : ρ j = algebraMap k K (c j) + u j * w := by
        simp only [hu]; field_simp; ring
      rw [this]
      exact add_mem (Subalgebra.algebraMap_mem _ _)
        (mul_mem (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)) (Algebra.subset_adjoin (Or.inl rfl)))
    haveI : Algebra.IsAlgebraic (Algebra.adjoin k S) K := ⟨fun κ => by
      obtain ⟨P, Q, hQ, hPQ⟩ := hfrac κ
      exact isAlgebraic_of_frac ρ _ hρA κ P Q hQ hPQ⟩
    obtain ⟨x, hxS, hind⟩ := KLOS.Bertini.ImageDimAmple.exists_algIndep_of_algebraic S
      (r := 3) (by exact_mod_cast h3)
    have hinj := hind.injective
    have key : ∃ g : Fin 2 → Fin 3, Function.Injective g ∧ ∀ i, x (g i) ≠ w := by
      by_cases h0 : x 0 = w
      · refine ⟨![1, 2], ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        · intro i; fin_cases i <;> simp <;> intro h <;> have := hinj (h.trans h0.symm) <;> simp at this
      · by_cases h1 : x 1 = w
        · refine ⟨![0, 2], ?_, ?_⟩
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
          · intro i; fin_cases i <;> simp
            · exact h0
            · intro h; have := hinj (h.trans h1.symm); simp at this
        · refine ⟨![0, 1], ?_, ?_⟩
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
          · intro i; fin_cases i <;> simp
            · exact h0
            · exact h1
    obtain ⟨g, hg, hgw⟩ := key
    refine ⟨p, hp, fun i => x (g i), fun i => ?_, hind.comp g hg⟩
    rcases hxS (g i) with h | ⟨j, hj⟩
    · exact absurd h (hgw i)
    · exact ⟨j, hj.symm⟩
  · exfalso
    push Not at hex
    have hρ : ∀ j, ρ j ∈ (⊥ : Subalgebra k K) := fun j => by
      rw [Algebra.mem_bot]; exact ⟨c j, by rw [sub_eq_zero.1 (hex j)]⟩
    haveI : Algebra.IsAlgebraic k K := ⟨fun κ => by
      obtain ⟨P, Q, hQ, hPQ⟩ := hfrac κ
      have := isAlgebraic_of_frac ρ ⊥ hρ κ P Q hQ hPQ
      obtain ⟨a, ha⟩ := Algebra.mem_bot.1 (aeval_mem_subalgebra ρ ⊥ hρ Q)
      obtain ⟨b, hb⟩ := Algebra.mem_bot.1 (aeval_mem_subalgebra ρ ⊥ hρ P)
      have ha0 : a ≠ 0 := by rintro rfl; apply hQ; rw [← ha]; simp
      have : κ = algebraMap k K (b / a) := by
        have hQ' : algebraMap k K a ≠ 0 := ha ▸ hQ
        rw [map_div₀, hb, ha, ← hPQ]
        rw [ha] at hQ'
        field_simp
      rw [this]; exact isAlgebraic_algebraMap _⟩
    rw [(trdeg_eq_zero_iff (R := k) (A := K)).2 inferInstance] at h3
    norm_num at h3

end KLOS.Ji.Tan

end
