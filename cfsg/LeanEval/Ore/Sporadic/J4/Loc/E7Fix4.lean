module

public import LeanEval.Ore.Sporadic.J4.Loc.E7Fix3

/-!
# `Fix_Ω(x7)` has at most `5` points, and `|C_J(x7)| ≤ 840`
-/

public section

namespace CertificateChecks.KernelJ4Count

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.GLQ MulAction
open CFSG.KC.J4Slp CFSG.KS.SporSch.J4B CFSG.KC.J4Q CFSG.KD.J4Q
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch
open CFSG.LeanEval.Ore.J4Loc CFSG.LeanEval.Ore.Cyclic

theorem rE_conj_J : rE * x7 * rE⁻¹ = x7 ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul, pow_two]; exact rE_conj

theorem not_conj_pow {c : ↥H} {j : ℕ} (hc : c * (⟨x7, x7_mem_H⟩ : ↥H) * c⁻¹ = (⟨x7, x7_mem_H⟩ : ↥H) ^ j)
    (hj : j = 3 ∨ j = 5 ∨ j = 6) : False := by
  have hx7 : x7 ^ 7 = 1 := x7_pow CertificateChecks.KernelJ4Q.matFacts
  have hcJ : (c : J) * x7 * (c : J)⁻¹ = x7 ^ j := by
    have := congrArg (fun a : ↥H => (a : J)) hc
    simpa using this
  obtain ⟨d, hd, hde⟩ := inv_conj_of_pow hx7 rE_conj_J hcJ hj
  have hcH : (c : J) ∈ Hj := by rw [← H_eq_Hj']; exact c.2
  have hd' : d ∈ Hj := (Subgroup.closure_le Hj).2 (by
    intro t ht
    rcases ht with rfl | ht
    · exact rE_mem
    · rw [Set.mem_singleton_iff.1 ht]; exact hcH) hd
  exact not_conj_x7_inv ⟨d, hd', hde⟩

theorem class_exists (j : ℕ) (hj0 : 0 < j) (hj7 : j < 7)
    (h : IsConj (⟨x7, x7_mem_H⟩ : ↥H) ((⟨x7, x7_mem_H⟩ : ↥H) ^ j)) :
    ∃ c : ↥S0, c * xs * c⁻¹ = xs ^ j := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  interval_cases j
  · exact ⟨1, by simp⟩
  · exact ⟨rs, rs_conj⟩
  · exact (not_conj_pow hc (Or.inl rfl)).elim
  · refine ⟨rs * rs, ?_⟩
    calc rs * rs * xs * (rs * rs)⁻¹ = rs * (rs * xs * rs⁻¹) * rs⁻¹ := by group
      _ = rs * xs ^ 2 * rs⁻¹ := by rw [rs_conj]
      _ = (rs * xs * rs⁻¹) ^ 2 := by rw [conj_pow]
      _ = (xs ^ 2) ^ 2 := by rw [rs_conj]
      _ = xs ^ 4 := by rw [← pow_mul]
  · exact (not_conj_pow hc (Or.inr (Or.inl rfl))).elim
  · exact (not_conj_pow hc (Or.inr (Or.inr rfl))).elim

theorem card_K_mul_le :
    Nat.card {s : ↥H // s ∈ S0 ∧ IsConj (⟨x7, x7_mem_H⟩ : ↥H) s} * 42 ≤ 33030144 := by
  have : Finite ↥S0 := inferInstance
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set hX : ↥H := ⟨x7, x7_mem_H⟩ with hXdef
  have hnd : ¬ 7 ^ 2 ∣ Nat.card ↥S0 := by rw [card_S0]; norm_num
  have hoX : orderOf hX = 7 := by rw [← Subgroup.orderOf_coe]; exact orderOf_x7
  have key := card_pred_mul_le (G := ↥S0) (p := 7) (x := xs) orderOf_xs hnd
    (fun s => IsConj hX (s : ↥H))
    (fun s g hs => hs.trans (isConj_iff.2 ⟨(g : ↥H), rfl⟩))
    (fun s hs => by
      obtain ⟨c, hc⟩ := isConj_iff.1 hs
      rw [← Subgroup.orderOf_coe, ← hc]
      exact (orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective hX).trans hoX)
    (fun j hj0 hj7 hP => class_exists j hj0 hj7 hP)
  have hle : Nat.card {s : ↥H // s ∈ S0 ∧ IsConj hX s} ≤ Nat.card {s : ↥S0 // IsConj hX (s : ↥H)} := by
    refine Nat.card_le_card_of_injective (fun s => (⟨⟨s.1, s.2.1⟩, s.2.2⟩ : {s : ↥S0 // IsConj hX (s : ↥H)}))
      ?_
    intro a b e
    have e1 : a.1 = b.1 := congrArg (fun y : {s : ↥S0 // IsConj hX (s : ↥H)} => ((y.1 : ↥S0) : ↥H)) e
    exact Subtype.ext e1
  have hC := card_cent_xs_ge
  rw [card_S0] at key
  have h1 := Nat.mul_le_mul hle (le_refl 42)
  have h2 := Nat.mul_le_mul (le_refl (Nat.card {s : ↥S0 // IsConj hX (s : ↥H)})) hC
  omega

end CertificateChecks.KernelJ4Count
