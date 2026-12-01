module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.NielsenSignedPair

@[expose] public section

/-! Resolving half-overlap ties by an elementary shear and simultaneous
conjugation. -/

namespace Submission.NielsenCancellationTie

open FreeGroup
open Submission.NielsenPairMoves
open Submission.NielsenMinimalPair
open Submission.FreeGroupCancellationLength
open scoped commutatorElement

private theorem exists_middle {α : Type*} {p s t q : List α}
    (he : p ++ s = t ++ q) (hlen : t.length ≤ p.length) :
    ∃ m, p = t ++ m ∧ q = m ++ s := by
  rcases List.append_eq_append_iff.mp he with ⟨m, hm, hq⟩ | ⟨m, hp, hq⟩
  · have hm0 : m = [] := by
      apply List.length_eq_zero_iff.mp
      have := congrArg List.length hm
      simp only [List.length_append] at this
      omega
    subst m
    simp only [List.append_nil, List.nil_append] at hm hq
    exact ⟨[], by simpa using hm.symm, by simpa using hq.symm⟩
  · exact ⟨m, hp, hq⟩

/-- If two half-overlaps have opposite outer words, the middle word would
be an inverse word followed by itself, hence trivial. -/
theorem opposite_outer_tie_impossible (x y : F) (hy : y ≠ 1)
    (h₁ : 2 * cancellation x y ≤ length y)
    (h₂ : 2 * cancellation y x⁻¹ ≤ length y) :
    cancellation x y + cancellation y x⁻¹ < length y := by
  by_contra hlt
  have heq : cancellation x y = cancellation y x⁻¹ := by omega
  have hlen : length y = 2 * cancellation x y := by omega
  obtain ⟨p, s, q, hx, hyw, _, _, hc⟩ := cancellation_decomposition x y
  obtain ⟨p', t, q', hyw', hxi, _, _, hc'⟩ := cancellation_decomposition y x⁻¹
  have hs : s.length = t.length := by omega
  have hxi' : x.toWord = invRev q' ++ t := by
    have h := congrArg invRev hxi
    simpa only [toWord_inv, invRev_invRev, invRev_append] using h
  have hst : s = t := List.append_inj_right' (hx.symm.trans hxi') hs
  have hp' : p' = invRev s := by
    have hv := hyw.symm.trans hyw'
    have hl : (invRev s).length = p'.length := by
      have h := congrArg List.length hyw'
      simp only [List.length_append] at h
      simp only [invRev, List.length_reverse, List.length_map]
      unfold length at hlen
      omega
    exact (List.append_inj_left hv hl).symm
  apply hy
  rw [← mk_toWord (x := y), hyw', hp', ← hst, ← mul_mk, ← inv_mk, inv_mul_cancel]

/-- In a minimal generating pair a cyclic triple `x,y,x` cannot erase its
middle word: a half-overlap tie gives a strict Nielsen shortening. -/
theorem same_outer_strict (x y : F) (hmin : IsMinimal (x, y))
    (hgen : generatedPair (x, y) = ⊤) (hy : y ≠ 1) :
    cancellation x y + cancellation y x < length y := by
  by_contra hlt
  have hb₁ := hmin.twice_cancellation_le
  have hswap : IsMinimal (y, x) := hmin.of_nielsen (NielsenEquivalent.swap x y)
    (by simp [weight, Nat.add_comm])
  have hb₂ := hswap.twice_cancellation_le
  have heq : cancellation x y = cancellation y x := by omega
  have hlen : length y = 2 * cancellation x y := by omega
  have hxy : length y ≤ length x := by omega
  obtain ⟨p, s, q, hx, hyw, _, _, hc⟩ := cancellation_decomposition x y
  obtain ⟨p', t, q', hyw', hx', _, _, hc'⟩ := cancellation_decomposition y x
  have hs : s.length = t.length := by omega
  have hq : q = t := by
    apply List.append_inj_right (hyw.symm.trans hyw')
    have h := congrArg List.length hyw'
    simp only [List.length_append] at h
    simp only [invRev, List.length_reverse, List.length_map]
    unfold length at hlen
    omega
  have hp_len : (invRev t).length ≤ p.length := by
    have h := congrArg List.length hx
    simp only [List.length_append] at h
    simp only [invRev, List.length_reverse, List.length_map]
    unfold length at hxy hlen
    omega
  obtain ⟨m, hm, hm'⟩ := exists_middle (hx.symm.trans hx') hp_len
  have hxf : x = (mk t)⁻¹ * mk m * mk s := by
    rw [← mk_toWord (x := x), hx, hm]
    simp only [← mul_mk, ← inv_mk]
  have hyf : y = (mk s)⁻¹ * mk t := by
    rw [← mk_toWord (x := y), hyw, hq]
    simp only [← mul_mk, ← inv_mk]
  have hshear : NielsenEquivalent (x, y) (x * y, y) := by
    simpa only [zpow_one] using NielsenEquivalent.shear x y 1
  have hgen' : generatedPair (x * y, y) = ⊤ := hshear.generatedPair_eq.symm.trans hgen
  have hconj := NielsenEquivalent.conjugate_pair_of_generates (x * y) y (mk t) hgen'
  have hnew : NielsenEquivalent (x, y) (mk m, mk t * (mk s)⁻¹) := by
    have h := hshear.trans hconj
    convert h using 1
    rw [hxf, hyf]
    group
  have hbound := hmin _ hnew
  have hm_len : length (mk m) ≤ m.length := FreeGroup.norm_mk_le
  have hts_len : length (mk t * (mk s)⁻¹) ≤ t.length + s.length := by
    rw [inv_mk, mul_mk]
    exact (FreeGroup.norm_mk_le).trans (by simp [invRev])
  have hxl : length x = t.length + m.length + s.length := by
    simp only [length, hx, hm, List.length_append, invRev,
      List.length_reverse, List.length_map]
  have hyl : length y = s.length + t.length := by
    simp only [length, hyw, hq, List.length_append, invRev,
      List.length_reverse, List.length_map]
  have hypos : 0 < length y := Nat.pos_of_ne_zero (fun h => hy ((length_eq_zero_iff y).mp h))
  change length x + length y ≤ length (mk m) + length (mk t * (mk s)⁻¹) at hbound
  omega

open Submission.NielsenSignedPair

/-- Strict cancellation inequality for every reduced signed triple in a
minimal noncommuting generating pair. -/
theorem triple_strict {p : F × F} (hmin : IsMinimal p)
    (hgen : generatedPair p = ⊤) (hnoncomm : ⁅p.1, p.2⁆ ≠ 1)
    (a b c : Letter) (hab : a.1 = b.1 → a.2 = b.2)
    (hbc : b.1 = c.1 → b.2 = c.2) :
    cancellation (value p a) (value p b) + cancellation (value p b) (value p c) <
      length (value p b) := by
  by_cases hi₁ : a.1 = b.1
  · exact triple_strict_of_repeat hmin hnoncomm a b c hab hbc
      (Or.inl (Prod.ext hi₁ (hab hi₁)))
  by_cases hi₂ : b.1 = c.1
  · exact triple_strict_of_repeat hmin hnoncomm a b c hab hbc
      (Or.inr (Prod.ext hi₂ (hbc hi₂)))
  have hi₃ : a.1 = c.1 := by
    have ha := a.1.isLt
    have hb := b.1.isLt
    have hc := c.1.isLt
    have hab' : a.1.val ≠ b.1.val := fun h => hi₁ (Fin.ext h)
    have hbc' : b.1.val ≠ c.1.val := fun h => hi₂ (Fin.ext h)
    apply Fin.ext
    omega
  by_cases hs : a.2 = c.2
  · have hac : a = c := Prod.ext hi₃ hs
    subst c
    have hn := signed_pair_nielsen p a b hi₁
    exact same_outer_strict _ _ (signed_pair_minimal hmin a b hi₁)
      (hn.generatedPair_eq.symm.trans hgen) (value_ne_one hnoncomm b)
  · have hv : value p c = (value p a)⁻¹ := by
      rcases a with ⟨i, s⟩
      rcases c with ⟨j, t⟩
      change i = j at hi₃
      subst j
      cases s <;> cases t <;> simp_all [value]
    have h₁ := (Submission.NielsenSignedPair.twice_cancellation_le hmin hnoncomm a b hab).2
    have h₂ := (Submission.NielsenSignedPair.twice_cancellation_le hmin hnoncomm b c hbc).1
    rw [hv] at h₂ ⊢
    exact opposite_outer_tie_impossible _ _ (value_ne_one hnoncomm b) h₁ h₂

end Submission.NielsenCancellationTie
