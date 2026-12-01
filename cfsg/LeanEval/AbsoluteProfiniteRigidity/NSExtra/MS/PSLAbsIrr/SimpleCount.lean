module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.SimpleLie
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Counting the candidate isomorphism types

* `card_projectiveSL_le`: `|PSL_n(K)| ≤ |K|^(n²)`;
* `alt_degree_le`: an alternating group of degree `m` with order `≤ q^(n²)` has `m ≤ q^(2n+2)`;
* `card_lieIndex_le`: at most `17 (B+1)^3` valid Lie-type indices have field order and rank `≤ B`.

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
* Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, LMS Lecture Notes 129 (1990), §2 (orders of the groups `d.Group`).
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag TauCeti

/-- `|PSL_n(K)| ≤ |K|^(n²)`. -/
theorem card_projectiveSL_le {n : ℕ} {K : Type} [Field K] [Fintype K] :
    Nat.card (projectiveSL n K) ≤ Fintype.card K ^ (n * n) := by
  classical
  calc Nat.card (projectiveSL n K) ≤ Nat.card (Matrix.SpecialLinearGroup (Fin n) K) :=
        Nat.card_le_card_of_surjective _ (proj_surjective n K)
    _ ≤ Nat.card (Matrix (Fin n) (Fin n) K) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = _ := by
        rw [Nat.card_eq_fintype_card]
        change Fintype.card (Fin n → Fin n → K) = _
        simp [Fintype.card_fun, ← pow_mul]

/-- An alternating group of degree `m` with order `≤ q^(n²)` has `m ≤ q^(2n+2)`. -/
theorem alt_degree_le {n q m : ℕ} (hq : 2 ≤ q)
    (hcard : Nat.card (alternatingGroup (Fin m)) ≤ q ^ (n * n)) : m ≤ q ^ (2 * n + 2) := by
  by_cases hm : m ≤ 2
  · calc m ≤ 2 := hm
      _ ≤ q := hq
      _ ≤ q ^ (2 * n + 2) := Nat.le_self_pow (by omega) q
  push Not at hm
  haveI : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have h1 := two_mul_nat_card_alternatingGroup (α := Fin m)
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at h1
  have h2 := Nat.factorial_mul_pow_sub_le_factorial (n := 2) (m := m) (by omega)
  have h3 : 2 ^ (m - 2) ≤ q ^ (n * n) := by
    have : 2 * 2 ^ (m - 2) ≤ 2 * Nat.card (alternatingGroup (Fin m)) := by
      rw [h1]; simpa using h2
    exact (Nat.le_of_mul_le_mul_left this (by norm_num)).trans hcard
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso
      have : 2 ^ (m - 2) ≤ 1 := by simpa using h3
      have := Nat.one_lt_two_pow (n := m - 2) (by omega)
      omega
    · exact h
  have h4 : q ^ (n * n) < 2 ^ (q * (n * n)) := by
    calc q ^ (n * n) < (2 ^ q) ^ (n * n) :=
          Nat.pow_lt_pow_left Nat.lt_two_pow_self (by positivity)
      _ = _ := by rw [← pow_mul]
  have h5 : m - 2 < q * (n * n) := by
    have := lt_of_le_of_lt h3 h4
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have h6 : n * n ≤ q ^ (2 * n) := by
    have : n < q ^ n := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq n)
    calc n * n ≤ q ^ n * q ^ n := Nat.mul_le_mul this.le this.le
      _ = _ := by rw [← pow_add]; ring_nf
  have h7 : m ≤ q * q ^ (2 * n) + 1 := by
    have := Nat.mul_le_mul_left q h6
    omega
  calc m ≤ q * q ^ (2 * n) + 1 := h7
    _ ≤ q ^ (2 * n + 2) := by
      have : 1 ≤ q * q ^ (2 * n) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc q * q ^ (2 * n) + 1 ≤ q * q ^ (2 * n) + q * q ^ (2 * n) := by omega
        _ = 2 * (q * q ^ (2 * n)) := by ring
        _ ≤ q * (q * q ^ (2 * n)) := Nat.mul_le_mul_right _ hq
        _ = _ := by ring

/-- Family tag of a Lie-type index. -/
def lieTag : LieTypeIndex → ℕ
  | .A _ _ => 0 | .twistedA _ _ => 1 | .B _ _ => 2 | .C _ _ => 3 | .D _ _ => 4
  | .twistedD _ _ => 5 | .E6 _ => 6 | .E7 _ => 7 | .E8 _ => 8 | .F4 _ => 9 | .G2 _ => 10
  | .twistedE6 _ => 11 | .trialityD4 _ => 12 | .suzuki _ => 13 | .reeG2 _ => 14
  | .reeF4 _ => 15 | .tits => 16

/-- `lieTag` takes values `< 17`. -/
theorem lieTag_lt (d : LieTypeIndex) : lieTag d < 17 := by cases d <;> simp [lieTag]

/-- Numerical encoding of a Lie-type index. -/
def lieEnc (d : LieTypeIndex) : ℕ × ℕ × ℕ × ℕ :=
  (lieTag d, NikolovSegal.T1.untwistedRank d, d.characteristic, d.fieldExponent)

/-- `lieEnc` is injective. -/
theorem lieEnc_injective : Function.Injective lieEnc := by
  intro a b h
  simp only [lieEnc, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases a <;> cases b <;>
    simp_all [lieTag, NikolovSegal.T1.untwistedRank,
      PrimePower.ext_iff] <;> omega

/-- At most `17 (B+1)^3` valid Lie-type indices have field order and `untwistedRank + 1` at most `B` (and the set is finite). -/
theorem card_lieIndex_le (B : ℕ) :
    Nat.card {d : ValidLieTypeIndex // d.fieldOrder ≤ B ∧ NikolovSegal.T1.untwistedRank d.1 + 1 ≤ B}
      ≤ 17 * (B + 1) ^ 3 ∧
    Finite {d : ValidLieTypeIndex // d.fieldOrder ≤ B ∧
      NikolovSegal.T1.untwistedRank d.1 + 1 ≤ B} := by
  classical
  let S : Finset (ℕ × ℕ × ℕ × ℕ) :=
    Finset.range 17 ×ˢ Finset.range (B + 1) ×ˢ Finset.range (B + 1) ×ˢ Finset.range (B + 1)
  have hS : S.card = 17 * (B + 1) ^ 3 := by simp [S]; ring
  have hf : ∃ f : {d : ValidLieTypeIndex // d.fieldOrder ≤ B ∧
      NikolovSegal.T1.untwistedRank d.1 + 1 ≤ B} → S, Function.Injective f := by
    refine ⟨fun d => ⟨lieEnc d.1.1, ?_⟩, ?_⟩
    · obtain ⟨⟨d, hd⟩, h1, h2⟩ := d
      have hpow : d.fieldOrder = d.characteristic ^ d.fieldExponent :=
        LieTypeIndex.fieldOrder_eq_characteristic_pow d
      have hp := d.characteristic_prime
      have hQ : d.fieldOrder ≤ B := h1
      have hpos : d.fieldExponent ≠ 0 := by
        intro h0
        have := LieTypeIndex.one_lt_fieldOrder d
        rw [hpow, h0, pow_zero] at this
        omega
      have hc : d.characteristic ≤ B := by
        refine le_trans ?_ hQ
        rw [hpow]; exact Nat.le_self_pow hpos _
      have he : d.fieldExponent ≤ B := by
        refine le_trans ?_ hQ
        rw [hpow]
        calc d.fieldExponent ≤ 2 ^ d.fieldExponent := Nat.lt_two_pow_self.le
          _ ≤ _ := Nat.pow_le_pow_left hp.two_le _
      simp only [S, lieEnc, Finset.mem_product, Finset.mem_range]
      refine ⟨lieTag_lt _, ?_, ?_, ?_⟩
      · have h2' : NikolovSegal.T1.untwistedRank d + 1 ≤ B := h2
        omega
      · omega
      · omega
    · intro a b hab
      exact Subtype.ext (Subtype.ext (lieEnc_injective (congrArg Subtype.val hab)))
  obtain ⟨f, hf⟩ := hf
  refine ⟨?_, Finite.of_injective f hf⟩
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_finsetCard] at this
  exact this.trans hS.le

end NikolovSegal.MS.APR
