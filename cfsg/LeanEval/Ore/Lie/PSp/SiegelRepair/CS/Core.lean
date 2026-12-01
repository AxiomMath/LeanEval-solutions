module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs

/-!
# Siegel repair, core lemma for one move

For a symmetric `M` that is not an outer product (`n ≥ 3`) there is a symmetric `S` with
`det (1 + S M) = 1` and `1 + S M` servable.  Used by `Rk2` (`M = C`, `S = B₀`) and by `RkB2`
(`M = B`, `S = -C₀`, transposed).

`Ind2 x y`: `x`, `y` are linearly independent, in the form of a nonvanishing `2 × 2` minor.
`S M = w₁ aᵀ + w₂ bᵀ` is the two-vector form; `H = [[a·w₁, a·w₂], [b·w₁, b·w₂]]`.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- linear independence of two vectors, as a nonvanishing `2 × 2` minor -/
@[expose] def Ind2 (x y : Fin n → K) : Prop := ∃ p q, x p * y q - x q * y p ≠ 0

theorem Ind2.cancel {x y : Fin n → K} (h : Ind2 x y) {α β : K} (e : α • x + β • y = 0) :
    α = 0 ∧ β = 0 := by
  obtain ⟨p, q, hm⟩ := h
  have e1 := congrFun e p
  have e2 := congrFun e q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2
  constructor
  · apply (mul_left_inj' hm).1
    linear_combination y q * e1 - y p * e2
  · apply (mul_left_inj' hm).1
    linear_combination x p * e2 - x q * e1

theorem Ind2.of_multiple {x y : Fin n → K} {c₁ c₂ : K} {z : Fin n → K} (h1 : x = c₁ • z)
    (h2 : y = c₂ • z) : ¬ Ind2 x y := by
  rintro ⟨p, q, hm⟩
  apply hm
  rw [h1, h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- the matrix `w₁ aᵀ + w₂ bᵀ` -/
@[expose] def Nmat (w₁ w₂ a b : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  vecMulVec w₁ a + vecMulVec w₂ b

theorem Nmat_mulVec (w₁ w₂ a b x : Fin n → K) :
    Nmat w₁ w₂ a b *ᵥ x = (a ⬝ᵥ x) • w₁ + (b ⬝ᵥ x) • w₂ := by
  ext i
  simp [Nmat, Matrix.add_mulVec, Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul,
    Finset.sum_add_distrib, mul_comm, mul_left_comm]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem vecMulVec_mulVec' (a b x : Fin n → K) : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp [Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

theorem exists_ne_ne (hn : 3 ≤ n) (p q : Fin n) : ∃ l : Fin n, l ≠ p ∧ l ≠ q := by
  have h1 : 1 ≤ ((Finset.univ : Finset (Fin n)).erase p).card := by
    have := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin n))) (a := p)
    simp only [Finset.card_univ, Fintype.card_fin] at this ⊢
    omega
  have h2 : 0 < (((Finset.univ : Finset (Fin n)).erase p).erase q).card := by
    have := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin n)).erase p) (a := q)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
      Fintype.card_fin] at this ⊢
    omega
  obtain ⟨l, hl⟩ := Finset.card_pos.1 h2
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
  exact ⟨l, hl.2, hl.1⟩

theorem Ind2.dual {a b : Fin n → K} (h : Ind2 a b) :
    ∃ x₁ x₂ : Fin n → K, a ⬝ᵥ x₁ = 1 ∧ b ⬝ᵥ x₁ = 0 ∧ a ⬝ᵥ x₂ = 0 ∧ b ⬝ᵥ x₂ = 1 := by
  obtain ⟨p, q, hm⟩ := h
  obtain ⟨m, hmd⟩ : ∃ m, m = a p * b q - a q * b p := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := hmd ▸ hm
  refine ⟨Pi.single p (b q / m) + Pi.single q (-(b p / m)),
    Pi.single p (-(a q / m)) + Pi.single q (a p / m), ?_, ?_, ?_, ?_⟩ <;>
  · simp only [dotProduct_add, dotProduct_single]
    field_simp
    first | linear_combination hmd | linear_combination (-1 : K) * hmd | ring

theorem Ind2.kernel (hn : 3 ≤ n) {a b : Fin n → K} (h : Ind2 a b) :
    ∃ x : Fin n → K, x ≠ 0 ∧ a ⬝ᵥ x = 0 ∧ b ⬝ᵥ x = 0 := by
  obtain ⟨p, q, hm⟩ := h
  obtain ⟨m, hmd⟩ : ∃ m, m = a p * b q - a q * b p := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := hmd ▸ hm
  have hpq : p ≠ q := by rintro rfl; apply hm; ring
  obtain ⟨l, hlp, hlq⟩ := exists_ne_ne hn p q
  refine ⟨Pi.single l 1 + Pi.single p ((a q * b l - a l * b q) / m) +
      Pi.single q ((b p * a l - a p * b l) / m), ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 l
    simp [Pi.single_apply, hlp, hlq] at this
  · simp only [dotProduct_add, dotProduct_single]
    field_simp
    subst hmd
    ring
  · simp only [dotProduct_add, dotProduct_single]
    field_simp
    subst hmd
    ring

theorem not_outer_N {w₁ w₂ a b : Fin n → K} (hW : Ind2 w₁ w₂) (hA : Ind2 a b) :
    ¬ ∃ u v : Fin n → K, vecMulVec u v = Nmat w₁ w₂ a b := by
  rintro ⟨a', b', h⟩
  obtain ⟨x₁, x₂, h1, h2, h3, h4⟩ := hA.dual
  have e1 := Nmat_mulVec w₁ w₂ a b x₁
  have e2 := Nmat_mulVec w₁ w₂ a b x₂
  rw [← h, vecMulVec_mulVec', h1, h2] at e1
  rw [← h, vecMulVec_mulVec', h3, h4] at e2
  simp only [one_smul, zero_smul, add_zero, zero_add] at e1 e2
  exact Ind2.of_multiple e1.symm e2.symm hW

theorem N_nonscalar (hn : 3 ≤ n) {w₁ w₂ a b : Fin n → K} (hW : Ind2 w₁ w₂) (hA : Ind2 a b)
    (c : K) : (1 : Matrix (Fin n) (Fin n) K) + Nmat w₁ w₂ a b ≠ c • 1 := by
  intro h
  have hN : Nmat w₁ w₂ a b = (c - 1) • (1 : Matrix (Fin n) (Fin n) K) := by
    rw [sub_smul, one_smul, ← h]; abel
  by_cases hc : c = 1
  · apply not_outer_N hW hA
    refine ⟨0, 0, ?_⟩
    rw [hN, hc]; simp
  · obtain ⟨x, hx0, hax, hbx⟩ := hA.kernel hn
    have := Nmat_mulVec w₁ w₂ a b x
    rw [hN, hax, hbx] at this
    simp only [zero_smul, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact hx0 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc))

theorem not_outer_N_sub_one (hn : 3 ≤ n) {w₁ w₂ a b : Fin n → K} (hW : Ind2 w₁ w₂)
    (hA : Ind2 a b)
    (hH : ¬ (a ⬝ᵥ w₁ = 1 ∧ a ⬝ᵥ w₂ = 0 ∧ b ⬝ᵥ w₁ = 0 ∧ b ⬝ᵥ w₂ = 1)) :
    ¬ ∃ u v : Fin n → K, vecMulVec u v = Nmat w₁ w₂ a b - 1 := by
  rintro ⟨a', b', h⟩
  have hN : Nmat w₁ w₂ a b = vecMulVec a' b' + 1 := by rw [h]; abel
  have hNx : ∀ x, Nmat w₁ w₂ a b *ᵥ x = (b' ⬝ᵥ x) • a' + x := by
    intro x; rw [hN, Matrix.add_mulVec, vecMulVec_mulVec', Matrix.one_mulVec]
  obtain ⟨x₀, hx0, hax, hbx⟩ := hA.kernel hn
  have hN00 : Nmat w₁ w₂ a b *ᵥ x₀ = 0 := by
    rw [Nmat_mulVec, hax, hbx]; simp
  have hN0 := hN00
  rw [hNx] at hN0
  have hτ : b' ⬝ᵥ x₀ ≠ 0 := by
    intro h0; rw [h0, zero_smul, zero_add] at hN0; exact hx0 hN0
  have ha' : a' = -((b' ⬝ᵥ x₀)⁻¹ • x₀) := by
    have h1 : (b' ⬝ᵥ x₀) • a' = -x₀ := eq_neg_of_add_eq_zero_left hN0
    calc a' = (b' ⬝ᵥ x₀)⁻¹ • ((b' ⬝ᵥ x₀) • a') := by rw [smul_smul, inv_mul_cancel₀ hτ, one_smul]
      _ = _ := by rw [h1, smul_neg]
  have hNa : Nmat w₁ w₂ a b *ᵥ a' = 0 := by
    rw [ha', Matrix.mulVec_neg, Matrix.mulVec_smul, hN00]; simp
  have key : ∀ x, Nmat w₁ w₂ a b *ᵥ (Nmat w₁ w₂ a b *ᵥ x) = Nmat w₁ w₂ a b *ᵥ x := by
    intro x
    conv_lhs => rw [hNx x]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hNa, smul_zero, zero_add]
  obtain ⟨x₁, x₂, h1, h2, h3, h4⟩ := hA.dual
  have e1 := Nmat_mulVec w₁ w₂ a b x₁
  have e2 := Nmat_mulVec w₁ w₂ a b x₂
  rw [h1, h2, one_smul, zero_smul, add_zero] at e1
  rw [h3, h4, one_smul, zero_smul, zero_add] at e2
  have k1 := key x₁
  have k2 := key x₂
  rw [e1] at k1
  rw [e2] at k2
  rw [Nmat_mulVec] at k1 k2
  apply hH
  have c1 : ((a ⬝ᵥ w₁ - 1) • w₁ + (b ⬝ᵥ w₁) • w₂ = 0) := by
    rw [sub_smul, one_smul]; rw [← sub_eq_zero] at k1; rw [← k1]; abel
  have c2 : ((a ⬝ᵥ w₂) • w₁ + (b ⬝ᵥ w₂ - 1) • w₂ = 0) := by
    rw [sub_smul, one_smul]; rw [← sub_eq_zero] at k2; rw [← k2]; abel
  obtain ⟨u1, u2⟩ := hW.cancel c1
  obtain ⟨u3, u4⟩ := hW.cancel c2
  exact ⟨by linear_combination u1, u3, u2, by linear_combination u4⟩

theorem det_one_add_N (w₁ w₂ a b : Fin n → K) :
    (1 + Nmat w₁ w₂ a b).det =
      (1 + a ⬝ᵥ w₁) * (1 + b ⬝ᵥ w₂) - (a ⬝ᵥ w₂) * (b ⬝ᵥ w₁) := by
  let Wm : Matrix (Fin n) (Fin 2) K := Matrix.of fun k l => ![w₁, w₂] l k
  let Am : Matrix (Fin 2) (Fin n) K := Matrix.of ![a, b]
  have hN : Nmat w₁ w₂ a b = Wm * Am := by
    ext i j
    simp [Nmat, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, Wm, Am]
  have e : Am * Wm = !![a ⬝ᵥ w₁, a ⬝ᵥ w₂; b ⬝ᵥ w₁, b ⬝ᵥ w₂] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, dotProduct, Wm, Am]
  rw [hN, Matrix.det_one_add_mul_comm, e, Matrix.det_fin_two]
  simp

theorem card_three_cast (h : Nat.card K = 3) : (3 : K) = 0 := by
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype K := Fintype.ofFinite K
  have := FiniteField.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card, h] at this
  exact_mod_cast this

theorem servable_of_N (hn : 3 ≤ n) {w₁ w₂ a b : Fin n → K} (hW : Ind2 w₁ w₂) (hA : Ind2 a b)
    (hH : ¬ (a ⬝ᵥ w₁ = 1 ∧ a ⬝ᵥ w₂ = 0 ∧ b ⬝ᵥ w₁ = 0 ∧ b ⬝ᵥ w₂ = 1)) :
    SiegelServable n K (1 + Nmat w₁ w₂ a b) := by
  refine ⟨fun c => N_nonscalar hn hW hA c, fun _ => ?_, fun h3 => ?_⟩
  · rw [add_sub_cancel_left]; exact not_outer_N hW hA
  · have h30 := card_three_cast h3
    have e : (1 : Matrix (Fin n) (Fin n) K) + Nmat w₁ w₂ a b + 1 = Nmat w₁ w₂ a b - 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
        linear_combination h30
      · simp [Matrix.one_apply, hij]
    rw [e]; exact not_outer_N_sub_one hn hW hA hH

end CFSG.LeanEval.Ore
