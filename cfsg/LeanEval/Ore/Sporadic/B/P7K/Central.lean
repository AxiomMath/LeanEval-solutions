module

public import LeanEval.Ore.Sporadic.B.P7K.Two

/-!
# P7K: the order-7 classes are non-central, so no central element of `⟨s⟩` has order dividing 7
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.LeanEval.Ore.CertKitBig Equiv

/-- the representative of class `c` does not commute with the letter `l`, seen at the base point -/
@[expose] def chkNC (c : ℕ) : Bool :=
  decide (ROR.getD c 0 ≠ 7) ||
    (List.range 5).any fun l =>
      LtN l (tv (REPN.getD c 0) (LtN (l + 5) 0)) != tv (REPN.getD c 0) 0

theorem ror_one : ∀ c < 27, ROR.getD c 0 = 1 → c = 12 := by decide +kernel

variable {s : Fin 5 → P 80640}

theorem p7K_central (hc : Chk) (hnc : ∀ c < 27, chkNC c = true)
    (hs : ∀ i : Fin 5, ∀ x < 80640, app (s i) x = LtN i x)
    (hle : Nat.card (GpS s) ≤ 80640) :
    ∀ g ∈ GpS s, (∀ i, s i * g = g * s i) → g ^ 7 = 1 → g = 1 := by
  obtain ⟨r, hmem, -, hord, hone, hcov, hev⟩ := p7K_main hc hs hle
  intro g hg hcomm h7
  obtain ⟨c, y, hy, hyg⟩ := hcov g hg
  -- g is central, so its conjugate equals g
  have hcen : ∀ z ∈ GpS s, z * g = g * z := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hcomm i
    | one => simp
    | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    | inv a _ ha => exact (Commute.inv_left (show Commute a g from ha))
  have hrc : r c = g := by
    rw [← hyg, hcen y hy]
    simp
  have hord7 : orderOf g ∣ 7 := orderOf_dvd_of_pow_eq_one h7
  have hRc : ROR.getD c 0 ∣ 7 := by rw [← hord c, hrc]; exact hord7
  by_cases h12 : (c : ℕ) = 12
  · have : c = ⟨12, by omega⟩ := Fin.ext h12
    rw [this, hone] at hrc
    exact hrc.symm
  · exfalso
    have h7' : ROR.getD c 0 = 7 := by
      have hdiv := (Nat.dvd_prime (by decide : Nat.Prime 7)).1 hRc
      rcases hdiv with h | h
      · -- order 1 only for the identity class
        exact absurd (ror_one c c.2 h) h12
      · exact h
    have hnc' := hnc c c.2
    unfold chkNC at hnc'
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      bne_iff_ne, ne_eq] at hnc'
    rcases hnc' with h | ⟨l, hl, hne⟩
    · exact h h7'
    · apply hne
      have hl5 : l < 5 := hl
      have hkey := hc.let_ 0 (by norm_num)
      unfold chkLet at hkey
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hkey
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hkey l hl5
      have hp : LtN (l + 5) 0 < 80640 := h2
      have hcl := hcomm ⟨l, hl5⟩
      have hev1 := hev c (LtN (l + 5) 0) hp
      have hev0 := hev c 0 (by norm_num)
      have hsp : app (s ⟨l, hl5⟩) (LtN (l + 5) 0) = 0 := by rw [hs ⟨l, hl5⟩ _ hp]; exact h4
      have hcl' := congrArg (fun z => app z (LtN (l + 5) 0)) hcl
      simp only [app_mul] at hcl'
      rw [hsp, ← hrc, hev0, hev1, hs ⟨l, hl5⟩ _ ?_] at hcl'
      · exact hcl'
      · rw [← hev1]; exact app_lt _ hp

end CFSG.LeanEval.Ore.P7K
