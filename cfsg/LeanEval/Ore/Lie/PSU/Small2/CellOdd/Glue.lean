module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.DetStep
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.MakeC
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.ImproveOdd
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.ReduceOdd
public import LeanEval.Ore.Lie.GLCore.Split

/-!
# Glue: `odd_adjust` from the leaves `exists_conj_C_ne`, `det_step`, `odd_nonscalar`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

theorem nonscalar_conj {n : ℕ} (c g : GL (Fin n) K)
    (h : ∀ a : K, (g : Matrix (Fin n) (Fin n) K) ≠ a • 1) :
    ∀ a : K, ((c * g * c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ≠ a • 1 := by
  intro a ha
  apply h a
  have e : g = c⁻¹ * (c * g * c⁻¹) * c := by group
  have h2 : ((c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (c : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [e, Units.val_mul, Units.val_mul, ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h2]

theorem rank_conj_val {n : ℕ} (c g : GL (Fin n) K) :
    (((c * g * c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1).rank =
      ((g : Matrix (Fin n) (Fin n) K) - 1).rank := by
  have h1 : (c : Matrix (Fin n) (Fin n) K) * ((c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : ((c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (c : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have : ((c * g * c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1 =
      (c : Matrix (Fin n) (Fin n) K) * ((g : Matrix (Fin n) (Fin n) K) - 1) *
        ((c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
  rw [this, GLCore.rank_conj_eq _ _ _ h1 h2]

theorem exists_ne_of_frobenius' {q : ℕ} (hσ : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2)
    (hq : 2 ≤ q) : ∃ x, σ x ≠ x := by
  classical
  by_contra hcon
  push Not at hcon
  haveI := Fintype.ofFinite K
  open Polynomial in
  have hne0 : (X ^ q - X : K[X]) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.natDegree) h0
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)] at this
    simp at this; omega
  open Polynomial in
  have hsub : (Finset.univ : Finset K) ⊆ (X ^ q - X : K[X]).roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0]
    have := hcon x
    rw [hσ x] at this
    simp [Polynomial.IsRoot, this]
  have hc := Finset.card_le_card hsub
  open Polynomial in
  have h2 : (X ^ q - X : K[X]).roots.toFinset.card ≤ q := by
    calc _ ≤ (X ^ q - X : K[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ q - X : K[X]).natDegree := Polynomial.card_roots' _
      _ = q := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)]; simp
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hK] at hc
  nlinarith

/-- **The heart of C1 (odd).** -/
theorem odd_adjust {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (g : GL (Fin (m + 1 + m)) K)
    (hg : g ∈ SUn σ (m + 1 + m))
    (hnc : ∀ a : K, (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) ≠ a • 1)
    {x z : GL (Fin (m + 1 + m)) K} (hx : x ∈ radUO σ m) (hz : z ∈ radVO σ m)
    (l : GL (Fin m) K) (d : Kˣ) (hd : (d : K) * σ d = 1)
    (hgeq : g = x * levEltO σ m l d * z)
    (hdet : (l : Matrix (Fin m) (Fin m) K).det * d = σ (l : Matrix (Fin m) (Fin m) K).det) :
    (∃ c ∈ SUn σ (m + 1 + m), ∃ x ∈ radUO σ m, ∃ z ∈ radVO σ m, ∃ l : GL (Fin m) K,
      (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det ∧
      (∀ a : K, (l : Matrix (Fin m) (Fin m) K) ≠ a • 1) ∧
      c * g * c⁻¹ = x * levEltO σ m l 1 * z) ∨
    (q = 2 ∧ ((g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) - 1).rank = 1) := by
  have hne := exists_ne_of_frobenius' hσq hK hq
  -- Step 1: make the lower-left block nonzero
  obtain ⟨c1, hc1, x1, hx1, z1, hz1, l1, d1, hd1, hg1eq, hdet1, hC1⟩ :
      ∃ c1 ∈ SUn σ (m + 1 + m), ∃ x1 ∈ radUO σ m, ∃ z1 ∈ radVO σ m, ∃ (l1 : GL (Fin m) K) (d1 : Kˣ),
        (d1 : K) * σ d1 = 1 ∧ c1 * g * c1⁻¹ = x1 * levEltO σ m l1 d1 * z1 ∧
        (l1 : Matrix (Fin m) (Fin m) K).det * d1 = σ (l1 : Matrix (Fin m) (Fin m) K).det ∧
        toBlocks₂₁ (rrO K m ((x1 * levEltO σ m l1 d1 * z1 : GL (Fin (m + 1 + m)) K) :
          Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) ≠ 0 := by
    by_cases hC : toBlocks₂₁ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) = 0
    · have hD : IsUnit (toBlocks₂₂ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))) := by
        obtain ⟨A, B, Y1, Y2, hrr, -⟩ := ldu_blocks' hσ hx hz l d
        rw [← hgeq] at hrr
        rw [hrr, toBlocks_fromBlocks₂₂, Matrix.isUnit_iff_isUnit_det, det_Dm]
        exact isUnit_iff_ne_zero.2 (inv_ne_zero ((map_ne_zero σ).2
          ((Matrix.isUnit_iff_isUnit_det _).1 l.isUnit).ne_zero))
      obtain ⟨c, hcS, hDc, hCc⟩ := exists_conj_C_ne hσ hne hm g hg hnc hD hC
      have hg'SU : c * g * c⁻¹ ∈ SUn σ (m + 1 + m) :=
        (SUn σ _).mul_mem ((SUn σ _).mul_mem hcS hg) ((SUn σ _).inv_mem hcS)
      obtain ⟨x', hx', z', hz', l', d', hd', hg'eq, hdet'⟩ := ldu_odd hσ _ hg'SU hDc
      exact ⟨c, hcS, x', hx', z', hz', l', d', hd', hg'eq, hdet', by rw [← hg'eq]; exact hCc⟩
    · exact ⟨1, (SUn σ _).one_mem, x, hx, z, hz, l, d, hd, by rw [hgeq]; simp, hdet,
        by rw [← hgeq]; exact hC⟩
  have hg1 : c1 * g * c1⁻¹ ∈ SUn σ (m + 1 + m) :=
    (SUn σ _).mul_mem ((SUn σ _).mul_mem hc1 hg) ((SUn σ _).inv_mem hc1)
  have hnc1 := nonscalar_conj c1 g hnc
  obtain ⟨A, B, Y1, Y2, hrr, hrel⟩ := ldu_blocks' hσ hx1 hz1 l1 d1
  have hY : Y1 ≠ 0 ∨ Y2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hC1
    rw [hrr, toBlocks_fromBlocks₂₁, hcon.1, hcon.2]
    simp
  obtain ⟨c2, hc2, x2, hx2, z2, hz2, l2, hl2, hg2eq⟩ := det_step hσq hσ hK hq hne
    (g := c1 * g * c1⁻¹) hg1 l1 A B Y1 Y2 (by rw [hg1eq]; exact hrr) hrel hY
  have hg2 : c2 * (c1 * g * c1⁻¹) * c2⁻¹ ∈ SUn σ (m + 1 + m) :=
    (SUn σ _).mul_mem ((SUn σ _).mul_mem (radUO_le_SUn hc2) hg1) ((SUn σ _).inv_mem (radUO_le_SUn hc2))
  have hnc2 := nonscalar_conj c2 _ hnc1
  have hC2 : toBlocks₂₁ (rrO K m (c2 * (c1 * g * c1⁻¹) * c2⁻¹ : GL (Fin (m + 1 + m)) K).val) ≠ 0 :=
    C_ne_conj_radUO hc2 (by rw [hg1eq]; exact hC1)
  rcases odd_nonscalar hσq hσ hK hq hm _ hg2 hnc2 hx2 hz2 l2 hl2 hg2eq hC2 with
    ⟨c3, hc3, x3, hx3, z3, hz3, l3, hl3, hnl3, hc3eq⟩ | ⟨hq2, hr⟩
  · refine Or.inl ⟨c3 * c2 * c1, (SUn σ _).mul_mem ((SUn σ _).mul_mem hc3 (radUO_le_SUn hc2)) hc1,
      x3, hx3, z3, hz3, l3, hl3, hnl3, ?_⟩
    rw [← hc3eq]; group
  · refine Or.inr ⟨hq2, ?_⟩
    rw [rank_conj_val, rank_conj_val] at hr
    exact hr
  

end CFSG.LeanEval.Ore.SUn.Cell
