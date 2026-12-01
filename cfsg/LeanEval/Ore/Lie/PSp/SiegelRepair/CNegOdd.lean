module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegBig

/-!
# `repair_C_neg`, `n ≥ 5` odd
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma dot_C_symm (C : Matrix (Fin n) (Fin n) K) (hC : Cᵀ = C) (x y : Fin n → K) :
    x ⬝ᵥ (C *ᵥ y) = y ⬝ᵥ (C *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hC, Matrix.vecMul_transpose, hC, dotProduct_comm]

lemma sym_eq_zero_of_quad (h2 : (2 : K) ≠ 0) (C : Matrix (Fin n) (Fin n) K) (hC : Cᵀ = C)
    (hQ : ∀ w, w ⬝ᵥ (C *ᵥ w) = 0) : C = 0 := by
  ext i j
  have h := hQ (Pi.single i 1 + Pi.single j 1)
  have hi := hQ (Pi.single i 1)
  have hj := hQ (Pi.single j 1)
  have hs := dot_C_symm C hC (Pi.single i 1) (Pi.single j 1)
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at h
  have e1 : (Pi.single i (1 : K) : Fin n → K) ⬝ᵥ (C *ᵥ Pi.single j 1) = C i j := by
    simp [Matrix.mulVec_single_one, dotProduct_single]
  have : (2 : K) * C i j = 0 := by
    rw [hi, hj, ← hs, e1] at h
    linear_combination h
  simpa [h2] using this

/-- `w` with `wᵀCw ≠ 0` outside the line `⟨u⟩`. -/
lemma exists_aniso_w (h2 : (2 : K) ≠ 0) (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) K) (hC : Cᵀ = C)
    (hC0 : C ≠ 0) (u : Fin n → K) (hu : u ≠ 0) :
    ∃ w : Fin n → K, w ⬝ᵥ (C *ᵥ w) ≠ 0 ∧ ∀ α : K, w ≠ α • u := by
  by_contra hcon
  push_neg at hcon
  -- every `w` off the line has `Q w = 0`
  have hoff : ∀ w, (∀ α : K, w ≠ α • u) → w ⬝ᵥ (C *ᵥ w) = 0 := by
    intro w hw
    by_contra hne
    obtain ⟨α, hα⟩ := hcon w hne
    exact hw α hα
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hu
  let j : Fin n := if i0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj : j ≠ i0 := by
    intro h
    by_cases h0 : i0.val = 0
    · simp [j, h0] at h; rw [← h] at h0; simp at h0
    · simp [j, h0] at h; exact h0 (by rw [← h])
  let z : Fin n → K := Pi.single j 1
  have hz : ∀ β : K, z ≠ β • u := by
    intro β hβ
    have h1 := congrFun hβ i0
    have h2' := congrFun hβ j
    simp only [z, Pi.single_apply, Pi.smul_apply, smul_eq_mul, if_neg hj.symm] at h1
    have : β = 0 := (mul_eq_zero.1 h1.symm).resolve_right hi0
    simp [z, this] at h2'
  have hzp : ∀ w, (∃ β : K, w = z + β • u) → w ⬝ᵥ (C *ᵥ w) = 0 := by
    rintro w ⟨β, rfl⟩
    apply hoff
    intro α hα
    apply hz (α - β)
    rw [sub_smul]; rw [← hα]; abel
  have e1 := hzp z ⟨0, by simp⟩
  have e2 := hzp (z + (1 : K) • u) ⟨1, rfl⟩
  have e3 := hzp (z + (-1 : K) • u) ⟨-1, rfl⟩
  have hu0 : u ⬝ᵥ (C *ᵥ u) = 0 := by
    simp only [one_smul, neg_smul, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct] at e2 e3
    have : (2 : K) * (u ⬝ᵥ (C *ᵥ u)) = 0 := by linear_combination e2 + e3 - 2 * e1
    simpa [h2] using this
  apply hC0
  apply sym_eq_zero_of_quad h2 C hC
  intro w
  by_cases hw : ∃ α : K, w = α • u
  · obtain ⟨α, rfl⟩ := hw
    simp [Matrix.mulVec_smul, hu0]
  · push_neg at hw
    exact hoff w hw

end CFSG.LeanEval.Ore
