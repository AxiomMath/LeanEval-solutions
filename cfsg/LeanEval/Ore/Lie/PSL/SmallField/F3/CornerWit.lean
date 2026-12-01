module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.CornerTable
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitCount

/-!
The corner witness table over an arbitrary field with three elements.
-/

public section

namespace CFSG.LeanEval.Ore.F3

universe u

variable {K : Type u} [Field K] [Fintype K]

/-- Polynomial conditions on four-vectors `c, r, u, l` over `K` defining an admissible corner configuration. -/
abbrev cornerOkK (c r u l : Fin 4 → K) : Prop :=
  r 0 * u 0 + r 1 * u 1 + r 2 * u 2 + r 3 * u 3 = 1 ∧ (u 2 ≠ 0 ∨ u 3 ≠ 0) ∧
  l 0 * u 0 + l 1 * u 1 + l 2 * u 2 + l 3 * u 3 = 1 ∧
  l 0 * u 1 + l 2 * u 2 + l 3 * u 3 = 0 ∧
  l 0 * c 0 + l 1 * c 1 + l 2 * c 2 + l 3 * c 3 = 1 ∧ l 0 ≠ 0 ∧ (l 2 ≠ 0 ∨ l 3 ≠ 0)

theorem exists_ringEquiv_zmod3 (hK : Fintype.card K = 3) : ∃ φ : ZMod 3 →+* K, Function.Bijective φ := by
  have h3 := hi_three_eq_zero hK
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : CharP K 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).2 (by exact_mod_cast h3)
  refine ⟨ZMod.castHom (dvd_refl 3) K, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨RingHom.injective _, by rw [ZMod.card, hK]⟩

theorem corner_witness (hK : Fintype.card K = 3) (c r : Fin 4 → K) (hc : c ≠ 0) (hr : r ≠ 0) :
    ∃ u l : Fin 4 → K, cornerOkK c r u l := by
  obtain ⟨φ, hφ⟩ := exists_ringEquiv_zmod3 hK
  have hinj := hφ.1
  set a : Fin 4 → ZMod 3 := fun i => Function.surjInv hφ.2 (c i) with ha_def
  set b : Fin 4 → ZMod 3 := fun i => Function.surjInv hφ.2 (r i) with hb_def
  have ha : ∀ i, φ (a i) = c i := fun i => Function.surjInv_eq hφ.2 (c i)
  have hb : ∀ i, φ (b i) = r i := fun i => Function.surjInv_eq hφ.2 (r i)
  have hna : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 ∨ a 3 ≠ 0 := by
    by_contra h
    push Not at h
    apply hc
    ext i
    fin_cases i
    · simp [← ha, h.1]
    · simp [← ha, h.2.1]
    · simp [← ha, h.2.2.1]
    · simp [← ha, h.2.2.2]
  have hnb : b 0 ≠ 0 ∨ b 1 ≠ 0 ∨ b 2 ≠ 0 ∨ b 3 ≠ 0 := by
    by_contra h
    push Not at h
    apply hr
    ext i
    fin_cases i
    · simp [← hb, h.1]
    · simp [← hb, h.2.1]
    · simp [← hb, h.2.2.1]
    · simp [← hb, h.2.2.2]
  have key := corner_tbl_ok (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) hna hnb
  set uz := cornerVec (cornerTbl (cornerCode ![a 0, a 1, a 2, a 3])
    (cornerCode ![b 0, b 1, b 2, b 3]) / 81) with huz
  set lz := cornerVec (cornerTbl (cornerCode ![a 0, a 1, a 2, a 3])
    (cornerCode ![b 0, b 1, b 2, b 3]) % 81) with hlz
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at k1 k2 k3 k4 k5 k6 k7
  refine ⟨fun i => φ (uz i), fun i => φ (lz i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg φ k1
    simpa [map_add, map_mul, hb] using this
  · rcases k2 with h | h
    · exact Or.inl (fun h0 => h (hinj (by simpa using h0)))
    · exact Or.inr (fun h0 => h (hinj (by simpa using h0)))
  · have := congrArg φ k3
    simpa [map_add, map_mul] using this
  · have := congrArg φ k4
    simpa [map_add, map_mul] using this
  · have := congrArg φ k5
    simpa [map_add, map_mul, ha] using this
  · exact fun h0 => k6 (hinj (by simpa using h0))
  · rcases k7 with h | h
    · exact Or.inl (fun h0 => h (hinj (by simpa using h0)))
    · exact Or.inr (fun h0 => h (hinj (by simpa using h0)))

end CFSG.LeanEval.Ore.F3
