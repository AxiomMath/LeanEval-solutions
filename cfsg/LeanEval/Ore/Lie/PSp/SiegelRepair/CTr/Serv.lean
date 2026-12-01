module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.NF
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Servability of `1 + u vᵀ + w z'ᵀ` (rank-two perturbation with independent pairs)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- `a, b` are linearly independent (a nonzero `2×2` minor) -/
@[expose] def Mn (a b : Fin n → K) : Prop := ∃ i j, a i * b j - a j * b i ≠ 0

lemma dual_of_minor {a b : Fin n → K} (h : Mn a b) :
    ∃ s1 s2 : Fin n → K, a ⬝ᵥ s1 = 1 ∧ b ⬝ᵥ s1 = 0 ∧ a ⬝ᵥ s2 = 0 ∧ b ⬝ᵥ s2 = 1 := by
  obtain ⟨i, j, hij⟩ := h
  have hne : i ≠ j := by rintro rfl; simp at hij
  refine ⟨(a i * b j - a j * b i)⁻¹ • (b j • Pi.single i 1 - b i • Pi.single j 1),
    (a i * b j - a j * b i)⁻¹ • (a i • Pi.single j 1 - a j • Pi.single i 1), ?_, ?_, ?_, ?_⟩
  · simp only [dotProduct_smul, dotProduct_sub, dotProduct_single, smul_eq_mul, mul_one]
    field_simp
  · simp only [dotProduct_smul, dotProduct_sub, dotProduct_single, smul_eq_mul, mul_one]
    ring
  · simp only [dotProduct_smul, dotProduct_sub, dotProduct_single, smul_eq_mul, mul_one]
    ring
  · simp only [dotProduct_smul, dotProduct_sub, dotProduct_single, smul_eq_mul, mul_one]
    field_simp

lemma Mn_comm {a b : Fin n → K} (h : Mn a b) : Mn b a := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨i, j, fun h0 => hij (by linear_combination -h0)⟩

lemma vecMulVec_mul_vecMulVec' (a b c d : Fin n → K) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  rw [vecMulVec_mul, vecMul_vecMulVec]
  ext i j
  simp [vecMulVec_apply, mul_assoc, mul_left_comm]

lemma vecMulVec_mulVec'_ctr (a b s : Fin n → K) : vecMulVec a b *ᵥ s = (b ⬝ᵥ s) • a := by
  ext i
  simp [Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, mul_comm,
    mul_left_comm]

/-- if `x yᵀ = u vᵀ + w z'ᵀ` with `v, z'` independent, then `u, w` are dependent -/
lemma not_rank1_of_minors {u v w z' x y : Fin n → K} (hvz : Mn v z') (huw : Mn u w)
    (h : vecMulVec x y = vecMulVec u v + vecMulVec w z') : False := by
  obtain ⟨s1, s2, h1, h2, h3, h4⟩ := dual_of_minor hvz
  have e1 := congrArg (fun M => M *ᵥ s1) h
  have e2 := congrArg (fun M => M *ᵥ s2) h
  simp only [vecMulVec_mulVec'_ctr, add_mulVec, h1, h2, h3, h4, one_smul, zero_smul, add_zero,
    zero_add] at e1 e2
  obtain ⟨i, j, hij⟩ := huw
  apply hij
  have a1 := congrFun e1 i
  have a2 := congrFun e1 j
  have b1 := congrFun e2 i
  have b2 := congrFun e2 j
  simp only [Pi.smul_apply, smul_eq_mul] at a1 a2 b1 b2
  rw [← a1, ← a2, ← b1, ← b2]
  ring

lemma two_ne_zero_of_card3 [Finite K] (hcard : Nat.card K = 3) : (2 : K) ≠ 0 := by
  have : Fintype K := Fintype.ofFinite K
  have h := FiniteField.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card, hcard] at h
  have h3 : (3 : K) = 0 := by exact_mod_cast h
  intro h2
  have : (3 : K) = 2 + 1 := by norm_num
  rw [this, h2] at h3
  simp at h3

/-- `P + 1` is not of rank one (`n = 3`, `q = 3`, `det P = 1`): otherwise `P² = 1`, i.e. `N² + 2N = 0`. -/
lemma not_rank1_plus [Finite K] (hcard : Nat.card K = 3) (hn3 : n = 3) {u v w z' x y : Fin n → K}
    (hvu : v ⬝ᵥ u = 0) (huw : Mn u w) (hvz : Mn v z') {P : Matrix (Fin n) (Fin n) K}
    (hP : P = 1 + vecMulVec u v + vecMulVec w z') (hdet : P.det = 1)
    (h : vecMulVec x y = P + 1) : False := by
  have h2 := two_ne_zero_of_card3 (K := K) hcard
  have hPx : P = (-1 : K) • 1 + vecMulVec x y := by
    rw [h]; simp [neg_smul]
  have hyx : y ⬝ᵥ x = 2 := by
    have e : P = (-1 : K) • (1 + vecMulVec (-x) y) := by
      rw [hPx, smul_add, neg_one_smul, neg_one_smul]
      ext a b; simp [vecMulVec_apply]
    have hm : (-1 : K) ^ n = -1 := by rw [hn3]; norm_num
    rw [e, Matrix.det_smul, det_one_add_vecMulVec', Fintype.card_fin, hm] at hdet
    simp at hdet
    linear_combination hdet
  have hPP : P * P = 1 := by
    have hXX : vecMulVec x y * vecMulVec x y = (2 : K) • vecMulVec x y := by
      rw [vecMulVec_mul_vecMulVec', hyx]
    rw [hPx]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hXX, smul_smul]
    ext a b
    simp [Matrix.one_apply]
    ring
  obtain ⟨s1, s2, h1, h2', h3, h4⟩ := dual_of_minor hvz
  have hPv : ∀ s : Fin n → K, P *ᵥ s = s + (v ⬝ᵥ s) • u + (z' ⬝ᵥ s) • w := by
    intro s
    rw [hP, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      vecMulVec_mulVec'_ctr, vecMulVec_mulVec'_ctr]
  have e1 : P *ᵥ (P *ᵥ s1) = s1 := by
    rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]
  rw [hPv s1, Matrix.mulVec_add, Matrix.mulVec_add, hPv s1, Matrix.mulVec_smul, hPv u, h1, h2'] at e1
  simp only [one_smul, zero_smul, Matrix.mulVec_zero, add_zero, hvu] at e1
  obtain ⟨i, j, hij⟩ := huw
  have a1 := congrFun e1 i
  have a2 := congrFun e1 j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a1 a2
  apply hij
  have hz1 : u i + u i + (z' ⬝ᵥ u) * w i = 0 := by linear_combination a1
  have hz2 : u j + u j + (z' ⬝ᵥ u) * w j = 0 := by linear_combination a2
  have : (2 : K) * (u i * w j - u j * w i) = 0 := by
    linear_combination (w j) * hz1 - (w i) * hz2
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 h2
  · exact h0

lemma serv_two [Finite K] (hn3 : Nat.card K = 3 → n = 3) {u v w z' : Fin n → K} (hvu : v ⬝ᵥ u = 0)
    (huw : Mn u w) (hvz : Mn v z') {P : Matrix (Fin n) (Fin n) K}
    (hP : P = 1 + vecMulVec u v + vecMulVec w z') (hdet : P.det = 1) : SiegelServable n K P := by
  have hN : P - 1 = vecMulVec u v + vecMulVec w z' := by rw [hP]; abel
  refine ⟨?_, ?_, fun hc ⟨x, y, h⟩ => not_rank1_plus hc (hn3 hc) hvu huw hvz hP hdet h⟩
  · intro c hc
    have hN' : vecMulVec u v + vecMulVec w z' = (c - 1) • (1 : Matrix (Fin n) (Fin n) K) := by
      rw [← hN, hc]; simp [sub_smul]
    have eu := congrArg (fun M => M *ᵥ u) hN'
    simp only [add_mulVec, vecMulVec_mulVec'_ctr, hvu, zero_smul, zero_add, smul_mulVec, one_mulVec]
      at eu
    obtain ⟨i, j, hij⟩ := id huw
    have a1 := congrFun eu i
    have a2 := congrFun eu j
    simp only [Pi.smul_apply, smul_eq_mul] at a1 a2
    have hc1 : c - 1 = 0 := by
      by_contra hne
      apply hij
      have : (c - 1) * (u i * w j - u j * w i) = 0 := by
        linear_combination (-(w j)) * a1 + (w i) * a2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hne
      · exact h
    rw [hc1, zero_smul] at hN'
    obtain ⟨s1, s2, h1, h2, h3, h4⟩ := dual_of_minor hvz
    have es := congrArg (fun M => M *ᵥ s1) hN'
    simp only [add_mulVec, vecMulVec_mulVec'_ctr, h1, h2, one_smul, zero_smul, add_zero,
      Matrix.zero_mulVec] at es
    obtain ⟨i, j, hij⟩ := huw
    apply hij
    rw [es]; simp
  · rintro - ⟨x, y, h⟩
    exact not_rank1_of_minors hvz huw (h.trans hN)

end CFSG.LeanEval.Ore
