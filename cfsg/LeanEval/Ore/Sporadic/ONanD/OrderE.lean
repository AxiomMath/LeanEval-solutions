module

public import Certificates.Kernel.SporCovBase.ONGlue
public import LeanEval.Ore.Sporadic.ONanD.RepWord

/-!
# O'Nan: element orders of the representatives, from the corpus word-equality engine `E`
(evaluation of words on the three base points through the packed tables `ONW.A, U0, B, U1`).
-/

public section

namespace CFSG.LeanEval.Ore.ONanD

open CFSG.Sporadic.ON

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

/-- the word in the order used by `wE` -/
@[expose] def revw (i : Fin 30) : List ℕ := (repWd i).reverse

open CFSG.KD.SporCov CFSG.KC.SporCov in
theorem fP_eq_letterJ {c : ℕ} (hc : c < 4) : fP ga gb c = FixKit.ONJ.letterJ c := by
  unfold fP FixKit.ONJ.letterJ
  interval_cases c <;> simp

open CFSG.KD.SporCov CFSG.KC.SporCov in
theorem wE_rev (w : List ℕ) (hw : ∀ l ∈ w, l < 4) : wE (fP ga gb) w.reverse = evalWord w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have hl : l < 4 := hw l List.mem_cons_self
    rw [List.reverse_cons, wE_append, ih fun x hx => hw x (List.mem_cons_of_mem _ hx)]
    simp [wE_cons, wE_nil, evalWord, fP_eq_letterJ hl]

open CFSG.KD.SporCovBase.ON CFSG.KD.SporCov CFSG.KC.SporCov in
theorem ord_check_one :
    ∀ i : Fin 30, (chW letP (repW (revw i) (ordTab i)) && E (repW (revw i) (ordTab i)) []) = true := by
  decide +kernel

open CFSG.KD.SporCovBase.ON CFSG.KD.SporCov CFSG.KC.SporCov in
theorem ord_check_ne :
    ∀ i : Fin 30, ∀ m ∈ List.range (ordTab i), 1 ≤ m → ordTab i % m = 0 →
      chW letP (repW (revw i) m) = true ∧ E (repW (revw i) m) [] = false := by
  decide +kernel

open CFSG.KD.SporCovBase.ON CFSG.KD.SporCov CFSG.KC.SporCov in
theorem rep_pow_ord (i : Fin 30) : rep i ^ ordTab i = 1 := by
  obtain ⟨hM, hc⟩ := model
  have hchk := ord_check_one i
  rw [Bool.and_eq_true] at hchk
  have e := hM.sound _ _ hchk.1 rfl hchk.2
  rw [hM.repW_eq, hM.nil] at e
  rw [rep_eq_word, ← wE_rev _ (repW_lt i)]
  exact e

open CFSG.KD.SporCovBase.ON CFSG.KD.SporCov CFSG.KC.SporCov in
theorem rep_pow_ne (i : Fin 30) (m : ℕ) (hm : 1 ≤ m) (hlt : m < ordTab i) (hdv : ordTab i % m = 0) :
    rep i ^ m ≠ 1 := by
  obtain ⟨hM, hc⟩ := model
  obtain ⟨h1, h2⟩ := ord_check_ne i m (List.mem_range.2 hlt) hm hdv
  intro h
  have e : wE (fP ga gb) (revw i) ^ m = 1 := by
    rw [revw, wE_rev _ (repW_lt i), ← rep_eq_word]; exact h
  have : wE (fP ga gb) (repW (revw i) m) = 1 := by rw [hM.repW_eq]; exact e
  have := hc _ h1 this
  rw [h2] at this
  exact Bool.false_ne_true this

/-- element orders of the class representatives -/
theorem order_rep (i : Fin 30) : orderOf (rep i) = ordTab i := by
  have hpos : 0 < ordTab i := by revert i; decide
  refine orderOf_eq_of_pow_and_pow_div_prime hpos (rep_pow_ord i) ?_
  intro p hp hpd
  obtain ⟨k, hk⟩ := hpd
  have hp2 := hp.two_le
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · exact h
  have hdiv : ordTab i / p = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
  rw [hdiv]
  refine rep_pow_ne i k hkpos ?_ ?_
  · nlinarith
  · rw [hk]; exact Nat.mul_mod_left p k

end CFSG.LeanEval.Ore.ONanD
