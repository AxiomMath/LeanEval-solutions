module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelFinal
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# SU₆ Siegel step over `𝔽₁₆`

The field hypotheses of `siegel_detbit` (`q = 4`, `σ x = x ^ 4`) for any field `K` of characteristic `2`
with `Nat.card K = 16`: involutivity of `σ`, norm and trace surjectivity onto the fixed field, a
non-fixed element, a primitive cube root of unity in the fixed field, and the instantiated
`siegel_detbit`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.F16

variable {K : Type} [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 16)

/-- The Frobenius power `x ↦ x ^ 4`. -/
@[expose] def frob4 (K : Type) [Field K] [CharP K 2] : K →+* K := iterateFrobenius K 2 2

theorem frob4_apply (x : K) : frob4 K x = x ^ 4 := by
  simp [frob4, iterateFrobenius_def]

include hK in
theorem pow_sixteen (x : K) : x ^ 16 = x := by
  haveI := Fintype.ofFinite K
  have h := FiniteField.pow_card x
  rwa [← Nat.card_eq_fintype_card, hK] at h

include hK in
theorem frob4_frob4 (x : K) : frob4 K (frob4 K x) = x := by
  rw [frob4_apply, frob4_apply, ← pow_mul, pow_sixteen hK]

theorem hq : 3 ≤ 4 := by norm_num

include hK in
theorem hK_sq : Nat.card K = 4 ^ 2 := by rw [hK]; norm_num

include hK in
theorem frob4_norm_surj : ∀ s : K, frob4 K s = s → ∃ a, a * frob4 K a = s :=
  CFSG.LeanEval.Ore.SU3.norm_surj (q := 4) (frob4 K) (fun x => frob4_apply x) (hK_sq hK) (by norm_num)

include hK in
theorem frob4_trace_surj : ∀ s : K, frob4 K s = s → ∃ b, b + frob4 K b = s :=
  CFSG.LeanEval.Ore.SU3.trace_surj (q := 4) (frob4 K) (fun x => frob4_apply x) (frob4_frob4 hK) (hK_sq hK) (by norm_num)

include hK in
theorem frob4_exists_not_fixed : ∃ c : K, frob4 K c ≠ c :=
  exists_not_fixed (q := 4) (frob4 K) (fun x => frob4_apply x) (hK_sq hK) (by norm_num)

include hK in
theorem frob4_fixed_ncard_le : {x : K | frob4 K x = x}.ncard ≤ 4 :=
  CFSG.LeanEval.Ore.SU3.fix_ncard_le (q := 4) (frob4 K) (fun x => frob4_apply x) (by norm_num)

include hK in
/-- A primitive cube root of unity, lying in the fixed field of `σ`. -/
theorem exists_cube_root : ∃ ω : K, ω ≠ 1 ∧ ω ^ 3 = 1 ∧ frob4 K ω = ω := by
  have hc : Nat.card Kˣ = 15 := by rw [Nat.card_units, hK]
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) 3 (by rw [hc]; norm_num)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro h
    have : g = 1 := Units.ext h
    rw [this, orderOf_one] at hg; norm_num at hg
  · have := pow_orderOf_eq_one g
    rw [hg] at this
    simpa using congrArg Units.val this
  · have h3 : ((g : Kˣ) : K) ^ 3 = 1 := by
      have := pow_orderOf_eq_one g
      rw [hg] at this
      simpa using congrArg Units.val this
    rw [frob4_apply, show (4 : ℕ) = 3 + 1 by rfl, pow_succ, h3, one_mul]

include hK in
/-- **Siegel det bit over `𝔽₁₆`**, with `σ = x ↦ x ^ 4`. -/
theorem siegel_detbit_f16 (hGF : GoodFlip (frob4 K)) {A : GL (Fin 6) K}
    (hA : A ∈ SUn (frob4 K) 6) (hne : A ≠ 1) :
    ∃ c ∈ Un (frob4 K) 6, ∃ (S₁ S₂ : Matrix (Fin 3) (Fin 3) K) (_ : HermM (frob4 K) S₁)
      (_ : HermM (frob4 K) S₂) (M : GL (Fin 3) K), OKcore (M : Matrix (Fin 3) (Fin 3) K) ∧
      c * A * c⁻¹ = lowerG S₁ * levG (frob4 K) M * upperG S₂ :=
  siegel_detbit (frob4 K) (fun x => frob4_apply x) (frob4_frob4 hK) (hK_sq hK) hGF hA hne

end CFSG.LeanEval.Ore.SUn.F16
