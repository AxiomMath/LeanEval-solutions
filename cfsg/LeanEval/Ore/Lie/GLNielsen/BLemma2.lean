module

public import LeanEval.Ore.Lie.GLNielsen.BLemma

/-!
# The B-lemma
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K]

theorem cycS_transpose_submatrix {n m : ℕ} (hm : 0 < m) (hms : m < n + 1) :
    (cycS K (n + 1)).transpose.submatrix (brPerm n m hm hms) (brPerm n m hm hms) = cycS K (n + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, cycS_apply, brPerm_apply]
  have key := brFun_rot hm hms
  have h1 : finRotate (n + 1) (brFun n m hms j) = brFun n m hms i ↔ finRotate (n + 1) i = j := by
    constructor
    · intro h
      have h2 : finRotate (n + 1) (brFun n m hms j) = finRotate (n + 1) (brFun n m hms (finRotate (n + 1) i)) := by
        rw [h, key]
      have h3 := (finRotate (n + 1)).injective h2
      have h4 := congrArg (brFun n m hms) h3
      rw [brFun_invol hm hms, brFun_invol hm hms] at h4
      exact h4.symm
    · intro h; rw [← h, key]
  simp only [h1]

theorem exists_X_cyc_succ {n : ℕ} (m : ℕ) (hm : 0 < m) (hms : m < n + 1)
    (Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hlow : ∀ i j : Fin (n + 1), ((i.val < m ↔ j.val < m) → i < j → Λ i j = 0))
    (hblk : ∀ i j : Fin (n + 1), m ≤ i.val → j.val < m → Λ i j = 0) (hd : ∀ i, Λ i i ≠ 0)
    {f : K[X]} (hf : f.Monic) (hfd : f.natDegree = n + 1) (hf0 : f.coeff 0 = - Λ.det) :
    ∃ Λ' : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
      (∀ i j : Fin (n + 1), ¬ (i.val < m ∧ m ≤ j.val) → Λ' i j = Λ i j) ∧
      IsCyc (Λ' * (cycS K (n + 1)).transpose) f := by
  set σ := brPerm n m hm hms with hσ
  have hσapp : ∀ i, σ i = brFun n m hms i := fun i => rfl
  have hinv : ∀ i, σ (σ i) = i := fun i => by rw [hσapp, hσapp, brFun_invol hm hms]
  have hU : ∀ i j : Fin (n + 1), j < i → (Λ.submatrix σ σ) i j = 0 := by
    intro i j hji
    simp only [Matrix.submatrix_apply]
    by_cases hs : i.val < m ↔ j.val < m
    · have hlt := brFun_lt_of_lt hm hms hs.symm hji
      exact hlow _ _ (by rw [hσapp, hσapp, brFun_lt_iff hm hms, brFun_lt_iff hm hms]; exact hs) hlt
    · have hji' := Fin.lt_def.1 hji
      have hjm : j.val < m := by by_contra h; exact hs ⟨fun h' => by omega, fun h' => by omega⟩
      have him : ¬ i.val < m := fun h => hs ⟨fun _ => hjm, fun _ => h⟩
      apply hblk
      · rw [hσapp]; by_contra h; exact him ((brFun_lt_iff hm hms i).1 (by omega))
      · rw [hσapp]; exact (brFun_lt_iff hm hms j).2 hjm
  have hd' : ∀ i, (Λ.submatrix σ σ) i i ≠ 0 := fun i => hd _
  have hdet : (Λ.submatrix σ σ).det = Λ.det := Matrix.det_submatrix_equiv_self σ Λ
  obtain ⟨U', hagree, hcyc⟩ := exists_Z_cyc m hm hms (Λ.submatrix σ σ) hU hd' hf hfd (by rw [hdet]; exact hf0)
  refine ⟨U'.submatrix σ σ, ?_, ?_⟩
  · intro i j hij
    simp only [Matrix.submatrix_apply]
    rw [hagree _ _ (by
      rintro ⟨h1, h2⟩
      rw [hσapp, brFun_lt_iff hm hms] at h1
      apply hij ⟨h1, ?_⟩
      by_contra h3
      have : (brFun n m hms j).val < m := (brFun_lt_iff hm hms j).2 (by omega)
      rw [hσapp] at h2; omega)]
    simp [hinv]
  · have hSS : cycS K (n + 1) * (cycS K (n + 1)).transpose = 1 := by
      rw [cycS, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel]
      ext i j
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]
    have h1 : IsCyc (U' * cycS K (n + 1)) f := by
      have := isCyc_conjM (cycS K (n + 1)).transpose (cycS K (n + 1)) cycS_transpose_mul_bl hSS hcyc
      have e : (cycS K (n + 1)).transpose * (cycS K (n + 1) * U') * cycS K (n + 1) =
          U' * cycS K (n + 1) := by
        rw [← Matrix.mul_assoc, cycS_transpose_mul_bl, Matrix.one_mul]
      rw [e] at this; exact this
    have h2 : ((U'.submatrix σ σ) * (cycS K (n + 1)).transpose).submatrix σ σ = U' * cycS K (n + 1) := by
      rw [← Matrix.submatrix_mul_equiv _ _ σ σ σ, Matrix.submatrix_submatrix,
        cycS_transpose_submatrix hm hms]
      congr 1
      ext i j
      simp [hinv]
    have h3 := isCyc_submatrix_equiv σ (h2 ▸ h1)
    have h4 : ((U'.submatrix σ σ * (cycS K (n + 1)).transpose).submatrix σ σ).submatrix σ σ =
        U'.submatrix σ σ * (cycS K (n + 1)).transpose := by
      ext i j; simp [hinv]
    rwa [h4] at h3

end CFSG.LeanEval.Ore.GLNielsen
