module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfChk
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfSide
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Tor

/-!
# ²E₆(3), node 1: fixed-point-freeness of a word `c` on `NegRadN` / `RadN` from witness tables (T3-F)

`fpf_neg_of_tabs`, `fpf_pos_of_tabs`: for a word `cW` of admissible level-`0` letters and witness tables
for layers `1, 2, 3` (`TabA`, `TabB`, `okS`), the element `gw cW` centralises nothing but `1` in the
radical.  Generic in `cW`; only the generated tables are element-specific.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6Core CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 3)

theorem lel_mem_G1N {l : ℕ × F9} (h : Good l) (h0 : lvl l.1 = 0) : lel E hFr l ∈ G1N k θ (nf 1) :=
  rootGroup_le_G1N (nf 1) (isRoot_proj (isRoot_idx h.1)) h0 (lel_mem_tw E hFr h)

theorem gw_mem_G1N : ∀ {w : List (ℕ × F9)}, (∀ l ∈ w, Good l ∧ lvl l.1 = 0) →
    gw E hFr w ∈ G1N k θ (nf 1)
  | [], _ => one_mem _
  | l :: w, h => by
    rw [gw_cons]
    exact Subgroup.mul_mem _ (lel_mem_G1N E hFr (h l (by simp)).1 (h l (by simp)).2)
      (gw_mem_G1N (fun l' hl' => h l' (by simp [hl'])))

theorem wtN1_apply' {θ : k →+* k} (β : Fin (twistedDatum k θ).rank → ℤ) :
    wtN (nf 1) β = 1 * β (nf 1) := by
  rw [one_mul]; rfl

/-- **Fixed-point-freeness on `NegRadN (nf 1) 1` from witness tables.** -/
theorem fpf_neg_of_tabs (hθ : ∀ c, θ (θ c) = c) (cW : List (ℕ × F9))
    (hcG : ∀ l ∈ cW, Good l ∧ lvl l.1 = 0) (t1 t2 t3 : List WEntry)
    (hA1 : TabA (-1) 1 t1) (hB1 : TabB (-1) 1 t1) (hok1 : ∀ e ∈ t1, e.okS cW)
    (hA2 : TabA (-1) 2 t2) (hB2 : TabB (-1) 2 t2) (hok2 : ∀ e ∈ t2, e.okS cW)
    (hA3 : TabA (-1) 3 t3) (hB3 : TabB (-1) 3 t3) (hok3 : ∀ e ∈ t3, e.okS cW) :
    ∀ z ∈ NegRadN k θ (nf 1) 1, gw E hFr cW * z = z * gw E hFr cW → z = 1 := by
  have hf : gw E hFr cW ∈ LeviN k θ (nf 1) hθ := G1N_le_leviN hθ (nf 1) (gw_mem_G1N E hFr hcG)
  have hcG' : ∀ l ∈ cW, Good l := fun l hl => (hcG l hl).1
  exact fpf_side3 hθ (-wtN (nf 1)) (radFilt_N hθ (nf 1)).2 (gw E hFr cW) hf
    (hsurj_tab E hFr cW hcG' _ (-1) negwtN1_apply 1 t1 hA1 hB1 hok1)
    (hsurj_tab E hFr cW hcG' _ (-1) negwtN1_apply 2 t2 hA2 hB2 hok2)
    (hsurj_tab E hFr cW hcG' _ (-1) negwtN1_apply 3 t3 hA3 hB3 hok3)

/-- **Fixed-point-freeness on `RadN (nf 1) 1` from witness tables.** -/
theorem fpf_pos_of_tabs (hθ : ∀ c, θ (θ c) = c) (cW : List (ℕ × F9))
    (hcG : ∀ l ∈ cW, Good l ∧ lvl l.1 = 0) (t1 t2 t3 : List WEntry)
    (hA1 : TabA 1 1 t1) (hB1 : TabB 1 1 t1) (hok1 : ∀ e ∈ t1, e.okS cW)
    (hA2 : TabA 1 2 t2) (hB2 : TabB 1 2 t2) (hok2 : ∀ e ∈ t2, e.okS cW)
    (hA3 : TabA 1 3 t3) (hB3 : TabB 1 3 t3) (hok3 : ∀ e ∈ t3, e.okS cW) :
    ∀ z ∈ RadN k θ (nf 1) 1, gw E hFr cW * z = z * gw E hFr cW → z = 1 := by
  have hf : gw E hFr cW ∈ LeviN k θ (nf 1) hθ := G1N_le_leviN hθ (nf 1) (gw_mem_G1N E hFr hcG)
  have hcG' : ∀ l ∈ cW, Good l := fun l hl => (hcG l hl).1
  exact fpf_side3 hθ (wtN (nf 1)) (radFilt_N hθ (nf 1)).1 (gw E hFr cW) hf
    (hsurj_tab E hFr cW hcG' _ 1 wtN1_apply' 1 t1 hA1 hB1 hok1)
    (hsurj_tab E hFr cW hcG' _ 1 wtN1_apply' 2 t2 hA2 hB2 hok2)
    (hsurj_tab E hFr cW hcG' _ 1 wtN1_apply' 3 t3 hA3 hB3 hok3)

end CFSG.LeanEval.Ore.ThreeFpf
