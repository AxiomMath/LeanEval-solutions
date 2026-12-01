module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.MaxClassDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.MaxClassCongr
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OrbitBound
public import CFSG.Open.StatedDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.UUnipotent
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.UUnipotentFam
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.UThree

/-!
# Minimal index of `PSU_n(q)` (node M-U)

`q ^ (n - 1) ≤ 4 m(PSU_n(q))²`. The model is `CFSG.Open.StatedProj (CFSG.Open.StatedSU n q K)`
with `|K| = q²` (unitary group for the standard hermitian form `(A^{(q)})ᵀ A = 1`). Landazuri–Seitz
in permutation form: after a change of basis to a Witt basis (the standard form is equivalent to
an antidiagonal one), take `Z` = centre of the unipotent radical of the stabiliser of a maximal
totally isotropic subspace (`≅` hermitian `k × k` matrices, `k = ⌊n/2⌋`, elementary abelian of order
`q^{k²}`) and `L ≅ GL_k(q²)` acting by `H ↦ A H A*`; nonzero characters have `≥ q^{2k-1}/2`
conjugates (for `n = 3`: `Z ≅ {a : a + a^q = 0} ≅ 𝔽_q`, `L ⊇` a torus acting by all norms, i.e. by
`𝔽_q^*`: `q - 1` conjugates). Since `2k - 1 ≥ (n - 1)/2`, this gives `q^{n-1} ≤ 4 m²`.
-/

@[expose] public section

namespace RandomGeneration

/-- Final arithmetic for the case `n ≥ 4`. -/
theorem arith_U (q m n M : ℕ) (hq2 : 2 ≤ q) (hm1 : 1 ≤ m) (hn : n - 1 ≤ 2 * m + 2)
    (h : (q ^ 2 - 1) / 2 * (q ^ 2) ^ (m - 1) + 1 ≤ M) : q ^ (n - 1) ≤ 4 * M ^ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have hQ : 4 ≤ q ^ 2 := by nlinarith
  have hkey : q ^ (r + 2) ≤ 2 * ((q ^ 2 - 1) / 2 * (q ^ 2) ^ r + 1) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [pow_zero, mul_one, zero_add]; omega
    · have h1 : q ^ 2 - 2 ≥ q := by
        have : q * q ≥ q + 2 := by nlinarith
        have : q ^ 2 = q * q := by ring
        omega
      have h2 : q ^ (r + 1) ≤ (q ^ 2) ^ r := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : q ^ (r + 2) ≤ (q ^ 2 - 2) * (q ^ 2) ^ r := by
        calc q ^ (r + 2) = q * q ^ (r + 1) := by ring
          _ ≤ (q ^ 2 - 2) * (q ^ 2) ^ r := Nat.mul_le_mul h1 h2
      have h4 : (q ^ 2 - 2) * (q ^ 2) ^ r ≤ 2 * ((q ^ 2 - 1) / 2) * (q ^ 2) ^ r :=
        Nat.mul_le_mul_right _ (by omega)
      calc q ^ (r + 2) ≤ 2 * ((q ^ 2 - 1) / 2) * (q ^ 2) ^ r := h3.trans h4
        _ ≤ _ := by rw [mul_add, mul_assoc]; omega
  have h5 : q ^ (r + 2) ≤ 2 * M := hkey.trans (by omega)
  calc q ^ (n - 1) ≤ q ^ (2 * (r + 1) + 2) := Nat.pow_le_pow_right (by omega) hn
    _ = (q ^ (r + 2)) ^ 2 := by ring
    _ ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left h5 2
    _ = 4 * M ^ 2 := by ring

open Matrix CFSG.Open in
/-- The case `n ≥ 4`: `q ^ (n - 1) ≤ 4 m(PSU_n(q))²`. -/
theorem psu_four_le_card_pow_le_minMaxIndex (K : Type) [Field K] [Fintype K] (n q : ℕ)
    (hn : 4 ≤ n) (hq : Fintype.card K = q ^ 2)
    [IsSimpleGroup (StatedProj (StatedSU n q K))] :
    q ^ (n - 1) ≤ 4 * minMaxIndex (StatedProj (StatedSU n q K)) ^ 2 := by
  classical
  have hq2 : 2 ≤ q := by
    have : 1 < Fintype.card K := Fintype.one_lt_card
    nlinarith
  obtain ⟨σ, hσq, hσ⟩ := exists_sigma K q hq
  obtain ⟨t, s, ht, hs, hne⟩ := exists_two_norm_neg_one K q hq hq2
  have ht' : σ t * t = -1 := by rw [hσq, ← ht]; ring
  have hs' : σ s * s = -1 := by rw [hσq, ← hs]; ring
  set m := n / 2 - 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hcard : Fintype.card (((Unit ⊕ Fin m) ⊕ (Unit ⊕ Fin m)) ⊕ Fin (n % 2)) = n := by
    simp; omega
  let e := Fintype.equivOfCardEq (by simpa using hcard :
    Fintype.card (((Unit ⊕ Fin m) ⊕ (Unit ⊕ Fin m)) ⊕ Fin (n % 2)) = Fintype.card (Fin n))
  obtain ⟨P, hP⟩ := exists_witt_basis (κ := Unit ⊕ Fin m) (ε := Fin (n % 2)) hσ t s ht' hs' hne
  let W : WittSetup σ n q (Unit ⊕ Fin m) (Fin (n % 2)) := ⟨hσ, hσq, e, P, hP⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have key := succ_le_minMaxIndex_of_family_U W (ι := Fin m) HmHom (fun x => adj_Hm hσ x)
    Hm_injective (MU σ m) ?_ _ (fun c₀ hc₀ => orbit_count_MU hσ hm1 c₀ hc₀)
  · rw [hq] at key
    exact arith_U q m n _ hq2 hm1 (by omega) key
  · rintro _ ⟨α, D, hcond, rfl⟩
    have hd : (α : K) * (D : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
      mul_ne_zero α.ne_zero (Matrix.GeneralLinearGroup.det D).ne_zero
    refine ⟨?_, blk α D, 1, by simp, ?_, fun x => by rw [Matrix.smul_mulVec]; exact blk_conj_Hm hσ α D x⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
      refine IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.2 ?_)) ?_
      · simpa using α.ne_zero
      · exact (Matrix.GeneralLinearGroup.det D).isUnit
    · rw [det_blk, map_inv₀, hcond]
      have := mul_inv_cancel₀ hd
      rw [_root_.mul_inv_rev] at this
      simpa using this

/-- **Node M-U**: `q ^ (n - 1) ≤ 4 m(PSU_n(q))²`. -/
theorem psu_card_pow_le_minMaxIndex (K : Type) [Field K] [Fintype K] (n q : ℕ) (hn : 3 ≤ n)
    (hq : Fintype.card K = q ^ 2)
    [IsSimpleGroup (CFSG.Open.StatedProj (CFSG.Open.StatedSU n q K))] :
    q ^ (n - 1) ≤ 4 * minMaxIndex (CFSG.Open.StatedProj (CFSG.Open.StatedSU n q K)) ^ 2 := by
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h
    have := psu_three_le_minMaxIndex (K := K) q hq
    simp only [show 3 - 1 = 2 from rfl]
    nlinarith
  · exact psu_four_le_card_pow_le_minMaxIndex K n q h hq

end RandomGeneration
