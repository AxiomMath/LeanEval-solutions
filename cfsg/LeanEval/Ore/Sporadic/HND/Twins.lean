module

public import LeanEval.Ore.Sporadic.HND.Inputs
public import LeanEval.Ore.Sporadic.HND.OrderRw
public import LeanEval.Ore.Sporadic.Rank.NotInv
public import LeanEval.Ore.Sporadic.Fusion.NonConj

/-!
# HN: non-conjugacy of twin classes with `Fix > 0` (fusion double count through `A₁₂`)
-/

public section

namespace CFSG.LeanEval.Ore.HND

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls CFSG.LeanEval.Ore.HNA12 _root_.Ore.HNFix

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Non-conjugacy of two classes meeting `A₁₂`, from the fusion double count: if `g ~ g'` the
`A₁₂`-classes fusing to either one all fuse to `g`, so `|C g| · (S + S') ≤ F |A₁₂|`; a lower bound
`L ≤ cAj j₀` for one fusing class contradicts `F |A₁₂| < L (S + S')`. -/
theorem noconj_fusion (i j : Fin 54) (hdisj : Disjoint (jTab i) (jTab j)) {j₀ : Fin 43}
    (hj₀ : j₀ ∈ jTab i) {L : ℕ} (hL : L ≤ cAj j₀)
    (hlt : fixTabC i * (Nat.factorial 12 / 2) < L * (fusSumC i + fusSumC j)) :
    ¬ IsConj (wordPH (repW i)) (wordPH (repW j)) := by
  have hcard := card_Kst bridge_kW
  have hB := bridge_kW
  unfold Bridge at hB
  obtain ⟨θ, hθ⟩ := hB
  have := HNCls.ph_pretransitive
  have hne : ∀ a b : (jTab i) ⊕ (jTab j), a ≠ b →
      ¬ IsConj (Sum.elim (fun a : jTab i => θ (repA a.1)) (fun a : jTab j => θ (repA a.1)) a)
        (Sum.elim (fun a : jTab i => θ (repA a.1)) (fun a : jTab j => θ (repA a.1)) b) := by
    intro a b hab h
    rcases a with a | a <;> rcases b with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
      have h' := (isConj_equiv_iff' θ _ _).1 h
    · exact repA_not_isConj (fun e => hab (by rw [Subtype.ext e])) h'
    · exact repA_not_isConj (fun e => Finset.disjoint_left.1 hdisj a.2 (by first | (rw [e]; exact b.2) | (rw [← e]; exact b.2))) h'
    · exact repA_not_isConj (fun e => Finset.disjoint_left.1 hdisj b.2 (by first | (rw [e]; exact a.2) | (rw [← e]; exact a.2))) h'
    · exact repA_not_isConj (fun e => hab (by rw [Subtype.ext e])) h'
  refine not_isConj_of_fusion_sum (K := Kst) (wordPH (repW i)) (wordPH (repW j))
    (fun a : jTab i => θ (repA a.1)) (fun a : jTab j => θ (repA a.1))
    (fun a => cAj a.1) (fun a => cAj a.1) ?_ ?_ hne ?_ (X := X) x0 rfl (fixTabC i)
    (hfix_all i).le (⟨j₀, hj₀⟩ : jTab i) L ?_ ?_
  · intro a; simpa [hθ] using hconj_all i a.1 a.2
  · intro a; simpa [hθ] using hconj_all j a.1 a.2
  · intro a
    rcases a with a | a <;>
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← card_centralizer_equiv' θ]
      exact (card_centralizer_repA a.1).le
  · show L ≤ Nat.card (Subgroup.centralizer {θ (repA j₀)})
    rw [← card_centralizer_equiv' θ, card_centralizer_repA]; exact hL
  · rw [hcard, Finset.sum_coe_sort (jTab i) (fun a => (Nat.factorial 12 / 2) / cAj a),
      Finset.sum_coe_sort (jTab j) (fun a => (Nat.factorial 12 / 2) / cAj a), jTab_sum, jTab_sum]
    exact hlt

theorem nc_5a5e : ¬ IsConj (repP 8) (repP 12) :=
  noconj_fusion 8 12 (by decide +kernel) (j₀ := 21) (by decide +kernel) (L := cAj 21) le_rfl
    (by decide +kernel)

theorem nc_10b10f : ¬ IsConj (repP 21) (repP 25) :=
  noconj_fusion 21 25 (by decide +kernel) (j₀ := 20) (by decide +kernel) (L := cAj 20) le_rfl
    (by decide +kernel)

theorem nc_35a35b : ¬ IsConj (repP 50) (repP 51) :=
  noconj_fusion 50 51 (by decide +kernel) (j₀ := 6) (by decide +kernel) (L := cAj 6) le_rfl
    (by decide +kernel)

/-- `19a`, `19b`: `19b` is the square of `19a`, a Sylow-19 normaliser count rules out conjugacy. -/
theorem nc_19a19b (hc : Nat.card (Subgroup.centralizer {repP 36}) ≤ cTab 36) :
    ¬ IsConj (repP 36) (repP 37) := by
  have hb : rwBase 37 = rwBase 36 := by decide +kernel
  have hpow : repP 37 = repP 36 ^ 2 := by
    unfold repP
    have h1 : repW 36 = rwBase 36 := by simp [repW, show rwK 36 = 1 by decide +kernel]
    have h2 : repW 37 = rep (rwBase 36) 2 := by
      simp [repW, rep, show rwK 37 = 2 by decide +kernel, hb]
    rw [h2, h1, wordPH_pow]
  have hord : orderOf (repP 36) = 19 := by
    have := ord_rw 36 rfl
    exact this
  have hcT : cTab 36 = 19 := by decide +kernel
  have hge : 19 ≤ Nat.card (Subgroup.centralizer {repP 36}) := by
    have hsub : Subgroup.zpowers (repP 36) ≤ Subgroup.centralizer {repP 36} := by
      rw [Subgroup.zpowers_le]; exact Subgroup.mem_centralizer_iff.2 (by simp)
    have := Subgroup.card_le_of_le hsub
    rwa [Nat.card_zpowers, hord] at this
  rw [hpow]
  refine Rank.not_isConj_pow_of_arith (p := 19) (c := 19) (k := 2) (by norm_num) hord ?_ ?_ ?_
  · rw [card_PH']; decide +kernel
  · have := hcT; omega
  · rw [card_PH']; decide +kernel

end CFSG.LeanEval.Ore.HND
