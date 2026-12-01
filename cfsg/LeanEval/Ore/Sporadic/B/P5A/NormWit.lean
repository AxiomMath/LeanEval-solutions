module

public import LeanEval.Ore.Sporadic.B.P5A.Hodd5A
public import LeanEval.Ore.Sporadic.B.P5ANn.Normalizer

/-!
# `H_P5A_norm_wit` is proved: `nFiveA` normalises `⟨sFiveA⟩` (acting by squaring) and centralises `E`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Dickson.I271

theorem norm_wit_generic {G : Type*} [Group G] (n t a b : G) (h1 : n * t = t * t * n)
    (h2 : n * a = a * n) (h3 : n * b = b * n) :
    n * t * n⁻¹ = t * t ∧ ∀ k ∈ Subgroup.closure ({a, b} : Set G), n * k = k * n := by
  refine ⟨by rw [mul_inv_eq_iff_eq_mul, h1], fun k hk => ?_⟩
  have hle : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.centralizer ({n} : Set G) := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | hx
    · exact Subgroup.mem_centralizer_iff.mpr fun h hh => by
        rw [Set.mem_singleton_iff.mp hh]; exact h2
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Subgroup.mem_centralizer_iff.mpr fun h hh => by
        rw [Set.mem_singleton_iff.mp hh]; exact h3
  exact (Subgroup.mem_centralizer_iff.mp (hle hk)) _ rfl

theorem H_P5A_norm_wit_holds : H_P5A_norm_wit := by
  obtain ⟨h1, h2, h3⟩ := CFSG.LeanEval.Ore.P5ANn.nFiveA_spec
  obtain ⟨e1, e2⟩ := norm_wit_generic (G := NativeSporadic.B) CFSG.LeanEval.Ore.P5ANn.nFiveA
    sFiveA hsAFive hsBFive (by simpa [pow_two] using h1) (by simpa using h2) (by simpa using h3)
  refine ⟨CFSG.LeanEval.Ore.P5ANn.nFiveA, 1, ?_, Nat.coprime_one_left 5, ?_⟩
  · simpa [pow_two] using e1
  · intro k hk
    exact e2 k hk

theorem hodd5A_of_nw (reps : Fin 8 → NativeSporadic.B) (hcov : HS2Cover reps)
    (hwit : H_P5A_outer_wit reps) :
    ∀ g ∈ Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B), sFiveA ∈ Subgroup.zpowers g →
      ¬ 3 ∣ orderOf g → g ∈ commutatorSet NativeSporadic.B :=
  hodd5A_of reps hcov hwit H_P5A_norm_wit_holds

end CFSG.LeanEval.Ore.P5A
