module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.MinusFrame
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeC.Witness

/-!
# `δ*`, type ²D, `n` odd, `q ≡ 3 (4)`: `-1` is a commutator in `Ω⁻` (node `qs-dstar-typeO-minus-z4`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO.MinusZ4

open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin QuadraticMap
  NikolovSegal.Quasisimple.DStar.TypeO.MinusFrame NikolovSegal.Quasisimple.DStar.TypeO.MinusRefl
open scoped commutatorElement

variable {K : Type} [Field K] [Finite K] {b c : K}

theorem exists_scale (h2 : (2 : K) ≠ 0) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hneg : ¬IsSquare (-1 : K)) : ∃ s : K, s ^ 2 * (c - b ^ 2 / 4) = 1 := by
  classical
  haveI := Fintype.ofFinite K
  have hD : ¬IsSquare (b ^ 2 - 4 * c) := by
    rintro ⟨r, hr⟩
    refine hirr ((-b + r) / 2) ?_
    field_simp
    linear_combination (-1 : K) * hr
  have hD0 : b ^ 2 - 4 * c ≠ 0 := fun h => hD (h ▸ ⟨0, by simp⟩)
  have h1 := quadraticChar_neg_one_iff_not_isSquare.2 hD
  have h1' := quadraticChar_neg_one_iff_not_isSquare.2 hneg
  have hsq : quadraticChar K (-(b ^ 2 - 4 * c)) = 1 := by
    rw [neg_eq_neg_one_mul, map_mul, h1, h1']; norm_num
  obtain ⟨m, hm⟩ := (quadraticChar_one_iff_isSquare (neg_ne_zero.2 hD0)).1 hsq
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hD0 (neg_eq_zero.1 (by rw [hm]; ring))
  have h4 : (4 : K) ≠ 0 := by
    have := mul_ne_zero h2 h2
    rwa [show (2 : K) * 2 = 4 by norm_num] at this
  refine ⟨2 / m, ?_⟩
  field_simp
  linear_combination (4 : K) * hm

/-- the first `x`-indices of the frame -/
@[expose] def exI (r : ℕ) : (Fin r × Fin 2) ⊕ Fin 1 → (Fin r × Fin 4) ⊕ Fin 2
  | Sum.inl (j, t) => Sum.inl (j, ⟨2 * t.val, by have := t.isLt; omega⟩)
  | Sum.inr _ => Sum.inr 0

/-- the `y`-indices of the frame -/
@[expose] def eyI (r : ℕ) : (Fin r × Fin 2) ⊕ Fin 1 → (Fin r × Fin 4) ⊕ Fin 2
  | Sum.inl (j, t) => Sum.inl (j, ⟨2 * t.val + 1, by have := t.isLt; omega⟩)
  | Sum.inr _ => Sum.inr 1

theorem exI_injective (r : ℕ) : Function.Injective (exI r) := by
  rintro (⟨j, t⟩ | z) (⟨j', t'⟩ | z') e
  · simp only [exI, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at e
    obtain ⟨rfl, e2⟩ := e
    have : t = t' := Fin.ext (by omega)
    rw [this]
  · simp [exI] at e
  · simp [exI] at e
  · rw [Subsingleton.elim z z']

theorem eyI_injective (r : ℕ) : Function.Injective (eyI r) := by
  rintro (⟨j, t⟩ | z) (⟨j', t'⟩ | z') e
  · simp only [eyI, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at e
    obtain ⟨rfl, e2⟩ := e
    have : t = t' := Fin.ext (by omega)
    rw [this]
  · simp [eyI] at e
  · simp [eyI] at e
  · rw [Subsingleton.elim z z']

theorem exI_ne_eyI (r : ℕ) (k l) : exI r k ≠ eyI r l := by
  rcases k with ⟨j, t⟩ | z <;> rcases l with ⟨j', t'⟩ | z' <;> simp [exI, eyI, Fin.ext_iff]
  intro _; omega

theorem exists_spin_commutator_neg (h2 : (2 : K) ≠ 0) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hneg : ¬IsSquare (-1 : K)) {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    ∃ X Y : spinGroup (quadMinus n K b c), ∀ v, spinAction _ ⁅X, Y⁆ v = -v := by
  obtain ⟨r, hr⟩ := hodd
  have hh : n - 1 = 2 * r := by omega
  obtain ⟨α, β, hαβ⟩ := TypeC.exists_sq_add_sq_neg_one h2
  obtain ⟨s, hs⟩ := exists_scale h2 hirr hneg
  have hoddK : Odd (Nat.card K) := by
    classical
    haveI := Fintype.ofFinite K
    have hc : ringChar K ≠ 2 := fun h => h2 (by
      have : ((2 : ℕ) : K) = 0 := by rw [← h]; exact ringChar.Nat.cast_ringChar
      exact_mod_cast this)
    rw [Nat.card_eq_fintype_card]
    exact Nat.odd_iff.2 (FiniteField.odd_card_of_char_ne_two hc)
  obtain ⟨a, a', haa⟩ := TypeA.exists_sq_add_sq hoddK (1 / 2 : K)
  have hab : 2 * (a ^ 2 + a' ^ 2) = 1 := by rw [haa]; field_simp
  have hQ := nondegenerate_polarBilin_quadMinus_of_finite n K hirr
  have hcard : Fintype.card ((Fin r × Fin 2) ⊕ Fin 1) = 2 * r + 1 := by
    simp [Fintype.card_sum]; ring
  have hdim : Module.finrank K (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K) =
      2 * Fintype.card ((Fin r × Fin 2) ⊕ Fin 1) := by
    rw [Module.finrank_fintype_fun_eq_card, hcard]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hr1 : 0 < r := by omega
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_comm_neg_one (Q := quadMinus n K b c) h2
    (by rw [hcard]; exact ⟨r, rfl⟩) hdim
    (fun k => uvec K b c hh α β s (exI r k)) (fun k => uvec K b c hh α β s (eyI r k))
    (fun k => Q_uvec K b c hh hαβ hs h2 _) (fun k => Q_uvec K b c hh hαβ hs h2 _)
    (fun k l hkl => by
      rw [polar_uvec K b c hh hαβ hs h2, if_neg (fun e => hkl (exI_injective r e))])
    (fun k l hkl => by
      rw [polar_uvec K b c hh hαβ hs h2, if_neg (fun e => hkl (eyI_injective r e))])
    (fun k l => by rw [polar_uvec K b c hh hαβ hs h2, if_neg (exI_ne_eyI r k l)])
    (Sum.inl (⟨0, hr1⟩, 0)) (Sum.inl (⟨0, hr1⟩, 1)) (by simp) a a' hab hQ
    (P := minusPair K b c ⟨0, by omega⟩) (P' := minusPair K b c ⟨1, by omega⟩)
    (minusPair_orth (by simp [Fin.ext_iff]))
  rw [← range_spinAction_quadMinus (by omega) hirr] at hA hB
  obtain ⟨X, rfl⟩ := hA
  obtain ⟨Y, rfl⟩ := hB
  exact ⟨X, Y, fun v => by rw [map_commutatorElement]; exact hAB v⟩

end NikolovSegal.Quasisimple.DStar.TypeO.MinusZ4
