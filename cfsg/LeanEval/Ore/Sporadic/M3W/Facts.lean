module

public import LeanEval.Ore.Sporadic.M3W.Data.Main
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBSys

/-!
# H_Excl′ input (ii): an involution `w3G` in `C(tbw)` inverting `QQ/⟨tbw⟩`

`w3G := gw wW` (word from `tools/s3b_data.py`, kernel-checked in `M3W/Data`, table `MWord/TabY`):
* `orderOf w3G = 2`, `w3G * tbw = tbw * w3G`;
* `w3G⁻¹ * tbq i * w3G = tbq i ^ 2 * tbw ^ cW i` for all `i : Fin 12`.
(`w3G` is a 2B involution, the central involution of `C(tbw)/QQ ≅ 2Suz`.)
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3W

open CFSG.Monster.Generated CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.Applications.LeanEval.Ore.Sporadic.M3W.Data

/-- the inverting involution -/
@[expose] noncomputable def w3G : Gmat := gw wW

/-- the `tbw`-exponents of the inversion -/
@[expose] def cW : Fin 12 → ℕ := ![1, 2, 1, 0, 2, 0, 2, 2, 2, 1, 0, 0]

private theorem E (i : ℕ) (hi : i < 14) :
    gw (pp.getD i ([], [])).1 = gw (pp.getD i ([], [])).2 := by
  apply Subtype.ext
  have h := m3w_eq
  interval_cases i
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2]

theorem w3G_mul_self : w3G * w3G = 1 := by
  have h := E 0 (by decide)
  change gw (wW ++ wW) = gw [] at h
  rwa [gw_append, gw_nil] at h

theorem w3G_comm : w3G * tbw = tbw * w3G := by
  have h := E 1 (by decide)
  change gw (wW ++ tbW) = gw (tbW ++ wW) at h
  rw [gw_append, gw_append] at h
  exact h.symm

private theorem conj0 : (gw wW) * tbq 0 * (gw wW) = tbq 0 ^ 2 * tbw ^ cW 0 := by
  have h := E 2 (by decide)
  change gw l2 = gw r2 at h
  simp only [l2, r2, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 0) * gw wW = gw (tbQ 0) ^ 2 * gw tbW ^ 1
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj1 : (gw wW) * tbq 1 * (gw wW) = tbq 1 ^ 2 * tbw ^ cW 1 := by
  have h := E 3 (by decide)
  change gw l3 = gw r3 at h
  simp only [l3, r3, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 1) * gw wW = gw (tbQ 1) ^ 2 * gw tbW ^ 2
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj2 : (gw wW) * tbq 2 * (gw wW) = tbq 2 ^ 2 * tbw ^ cW 2 := by
  have h := E 4 (by decide)
  change gw l4 = gw r4 at h
  simp only [l4, r4, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 2) * gw wW = gw (tbQ 2) ^ 2 * gw tbW ^ 1
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj3 : (gw wW) * tbq 3 * (gw wW) = tbq 3 ^ 2 * tbw ^ cW 3 := by
  have h := E 5 (by decide)
  change gw l5 = gw r5 at h
  simp only [l5, r5, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 3) * gw wW = gw (tbQ 3) ^ 2 * gw tbW ^ 0
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj4 : (gw wW) * tbq 4 * (gw wW) = tbq 4 ^ 2 * tbw ^ cW 4 := by
  have h := E 6 (by decide)
  change gw l6 = gw r6 at h
  simp only [l6, r6, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 4) * gw wW = gw (tbQ 4) ^ 2 * gw tbW ^ 2
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj5 : (gw wW) * tbq 5 * (gw wW) = tbq 5 ^ 2 * tbw ^ cW 5 := by
  have h := E 7 (by decide)
  change gw l7 = gw r7 at h
  simp only [l7, r7, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 5) * gw wW = gw (tbQ 5) ^ 2 * gw tbW ^ 0
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj6 : (gw wW) * tbq 6 * (gw wW) = tbq 6 ^ 2 * tbw ^ cW 6 := by
  have h := E 8 (by decide)
  change gw l8 = gw r8 at h
  simp only [l8, r8, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 6) * gw wW = gw (tbQ 6) ^ 2 * gw tbW ^ 2
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj7 : (gw wW) * tbq 7 * (gw wW) = tbq 7 ^ 2 * tbw ^ cW 7 := by
  have h := E 9 (by decide)
  change gw l9 = gw r9 at h
  simp only [l9, r9, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 7) * gw wW = gw (tbQ 7) ^ 2 * gw tbW ^ 2
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj8 : (gw wW) * tbq 8 * (gw wW) = tbq 8 ^ 2 * tbw ^ cW 8 := by
  have h := E 10 (by decide)
  change gw l10 = gw r10 at h
  simp only [l10, r10, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 8) * gw wW = gw (tbQ 8) ^ 2 * gw tbW ^ 2
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj9 : (gw wW) * tbq 9 * (gw wW) = tbq 9 ^ 2 * tbw ^ cW 9 := by
  have h := E 11 (by decide)
  change gw l11 = gw r11 at h
  simp only [l11, r11, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 9) * gw wW = gw (tbQ 9) ^ 2 * gw tbW ^ 1
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj10 : (gw wW) * tbq 10 * (gw wW) = tbq 10 ^ 2 * tbw ^ cW 10 := by
  have h := E 12 (by decide)
  change gw l12 = gw r12 at h
  simp only [l12, r12, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 10) * gw wW = gw (tbQ 10) ^ 2 * gw tbW ^ 0
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h
private theorem conj11 : (gw wW) * tbq 11 * (gw wW) = tbq 11 ^ 2 * tbw ^ cW 11 := by
  have h := E 13 (by decide)
  change gw l13 = gw r13 at h
  simp only [l13, r13, gw_append, gw_nil] at h
  show gw wW * gw (tbQ 11) * gw wW = gw (tbQ 11) ^ 2 * gw tbW ^ 0
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] at h ⊢
  exact h

theorem w3G_inv : w3G⁻¹ = w3G := inv_eq_of_mul_eq_one_right w3G_mul_self

theorem w3G_conj (i : Fin 12) : w3G⁻¹ * tbq i * w3G = tbq i ^ 2 * tbw ^ cW i := by
  rw [w3G_inv]
  fin_cases i
  exacts [conj0, conj1, conj2, conj3, conj4, conj5, conj6, conj7, conj8, conj9, conj10, conj11]

theorem w3G_ne_one : w3G ≠ 1 := by
  intro e
  have h := w3G_conj 0
  rw [e, inv_one, one_mul, mul_one] at h
  have h1 : tbq 0 * tbw = 1 := by
    have h' := congrArg (fun x => (tbq 0)⁻¹ * x) h
    simp only [inv_mul_cancel, pow_two, mul_assoc, inv_mul_cancel_left] at h'
    have hc : cW 0 = 1 := rfl
    rw [hc, pow_one] at h'
    exact h'.symm
  have h0 : tbq 0 = tbw⁻¹ := eq_inv_of_mul_eq_one_left h1
  have hc : Commute (tbq 0) (tbq 1) := by
    rw [h0]; exact (tbSys_good.zs 1 : Commute tbw (tbq 1)).inv_left
  have e1 : (tbq 0)⁻¹ * tbq 1 * tbq 0 = tbq 1 := by
    rw [mul_assoc, ← hc.eq, inv_mul_cancel_left]
  apply CFSG.AGLEmbedding.Norton.MON5_7.tbw_ne_one
  rw [tbw_eq_bcomm, mul_assoc (tbq 1)⁻¹, mul_assoc (tbq 1)⁻¹, e1, inv_mul_cancel]

theorem orderOf_w3G : orderOf w3G = 2 :=
  orderOf_eq_prime (by rw [pow_two]; exact w3G_mul_self) w3G_ne_one

end CFSG.LeanEval.Ore.M3W

end
