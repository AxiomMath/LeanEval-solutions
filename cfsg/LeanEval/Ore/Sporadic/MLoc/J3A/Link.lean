module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Core

/-!
# J3A: the matrices of the chain gens `gs j` are the codes `L (2j)` (given the Boolean checks)
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.J3A

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.KD.BrFi24 CFSG.KS.Mat3
  CertificateChecks.KernelSpor.Fi24Rels

theorem Q_of_okV {L : ℕ → ℕ} (hV : okV L = true) : ∀ l < 26, Canon3 609961 (L l) := by
  intro l hl
  unfold okV at hV
  exact hs.vld_q _ (List.all_eq_true.1 hV l (List.mem_range.2 hl))

theorem inv_of_okI {L : ℕ → ℕ} (hV : okV L = true) (hI : okI L = true) {j : ℕ} (hj : j < 13)
    {g : J} (hg : mat3 781 609961 (L (2 * j)) = mat g) :
    mat3 781 609961 (L (2 * j + 1)) = mat g⁻¹ := by
  have hQ := Q_of_okV hV
  unfold okI at hI
  have h1 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 hI j (List.mem_range.2 hj))
  obtain ⟨-, h2⟩ := hs.mul_sound (L (2 * j)) (L (2 * j + 1)) (hQ _ (by omega)) (hQ _ (by omega))
  rw [h1, hs.one_mt, hg] at h2
  calc mat3 781 609961 (L (2 * j + 1)) = (mat g⁻¹ * mat g) * mat3 781 609961 (L (2 * j + 1)) := by
        rw [mat_inv_mul, one_mul]
    _ = mat g⁻¹ * (mat g * mat3 781 609961 (L (2 * j + 1))) := by rw [mul_assoc]
    _ = mat g⁻¹ := by rw [← h2, mul_one]

theorem gs_mat {L : ℕ → ℕ} (hV : okV L = true) (hI : okI L = true)
    (hW : ∀ j, 2 ≤ j → j < 13 → okW L j = true)
    (h0 : mat3 781 609961 (L 0) = mat a) (h2 : mat3 781 609961 (L 2) = mat b) :
    ∀ j < 13, mat3 781 609961 (L (2 * j)) = mat (gs j) ∧
      mat3 781 609961 (L (2 * j + 1)) = mat (gs j)⁻¹ := by
  have hQ := Q_of_okV hV
  have hA : mat3 781 609961 (L 1) = mat a⁻¹ := inv_of_okI hV hI (j := 0) (by norm_num) h0
  have hB : mat3 781 609961 (L 3) = mat b⁻¹ := inv_of_okI hV hI (j := 1) (by norm_num) h2
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    suffices hmain : mat3 781 609961 (L (2 * j)) = mat (gs j) from
      ⟨hmain, inv_of_okI hV hI hj hmain⟩
    by_cases hj0 : j = 0
    · subst hj0; rw [gs_zero]; exact h0
    by_cases hj1 : j = 1
    · subst hj1; rw [gs_one]; exact h2
    have hj2 : 2 ≤ j := by omega
    have hw := hW j hj2 hj
    unfold okW at hw
    rw [Bool.and_eq_true] at hw
    obtain ⟨hw1, hw2⟩ := hw
    have hw1' := Nat.eq_of_beq_eq_true hw1
    have hw2' := List.all_eq_true.1 hw2
    set W := (CFSG.Sporadic.Fi24.Native.chainWords ())[j]! with hWdef
    have hz : ∀ z ∈ W, z.natAbs ≤ 2 ∨ z.natAbs < j + 3 := fun z hz => by
      simpa using hw2' z hz
    have hz' : ∀ z ∈ W, z.natAbs ≤ 2 ∨ 2 * (z.natAbs - 3) + 1 < 26 := fun z hzW => by
      rcases hz z hzW with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    obtain ⟨-, hs2⟩ := wcode_spec hQ W hz'
    rw [← hw1', hs2]
    rw [gs, Sporadic.Fi23.slpG_eq, ← hWdef]
    show _ = matHom (wordG _ W)
    unfold wordG
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro z hzW
    show mat3 781 609961 (letCode L z) = matHom _
    unfold letCode
    by_cases h2z : z.natAbs ≤ 2
    · simp only [h2z, if_true]
      unfold genG
      by_cases e1 : z = 1
      · simp only [e1, if_true]; exact h0
      by_cases e2 : z = -1
      · simp only [e2, if_true, if_neg (show ¬ ((-1 : ℤ) = 1) by decide)]; exact hA
      by_cases e3 : z = 2
      · simp only [e3, if_true, if_neg (show ¬ ((2 : ℤ) = 1) by decide),
          if_neg (show ¬ ((2 : ℤ) = -1) by decide)]; exact h2
      · simp only [e1, e2, e3, if_false]; exact hB
    · have hlt : z.natAbs - 3 < j := by
        rcases hz z hzW with h | h
        · exact absurd h h2z
        · omega
      simp only [h2z, if_false, hlt, if_true]
      have hih := ih (z.natAbs - 3) hlt (by omega)
      by_cases hzp : 0 < z
      · simp only [hzp, if_true]; exact hih.1
      · simp only [hzp, if_false]; exact hih.2

end CFSG.LeanEval.Ore.J3A
