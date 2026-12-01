module

public import LeanEval.Ore.Sporadic.Co3.GensCodes

/-!
# Co3: representatives as commutators of words

`repP WA WB = ⁅ev WA, ev WB⁆` and its packed code `repC WA WB`.
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.Certificates CFSG.Sporadic.Schreier.Co3 CFSG.LeanEval.Ore.Sporadic

theorem xor1_mod4 (k : ℕ) : (k ^^^ 1) % 4 = (k % 4) ^^^ 1 := by
  have := Nat.xor_mod_two_pow (n := 2) (a := k) (b := 1)
  simpa using this

theorem lt_xor (k : ℕ) : lt ((k ^^^ 1) % 4) = (lt (k % 4))⁻¹ := by
  rw [xor1_mod4]
  have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [h, lt]

theorem ev_eq_prod (w : List ℕ) (a : Equiv.Perm (Fin 276)) :
    w.foldl (fun acc k => acc * lt (k % 4)) a = a * (w.map fun k => lt (k % 4)).prod := by
  induction w generalizing a with
  | nil => simp
  | cons k w ih => simp [List.foldl_cons, ih, mul_assoc]

theorem ev_invW (w : List ℕ) : ev lt (invW w) = (ev lt w)⁻¹ := by
  unfold ev invW
  rw [ev_eq_prod, ev_eq_prod, one_mul, one_mul, List.prod_inv_reverse, List.map_reverse,
    List.map_map, List.map_map]
  congr 2
  apply List.map_congr_left
  intro k _
  simp [lt_xor]

/-- The representative `⁅ev WA, ev WB⁆` (as a permutation). -/
@[expose] noncomputable def repP (WA WB : List ℕ) : Equiv.Perm (Fin 276) :=
  ev lt WA * ev lt WB * (ev lt WA)⁻¹ * (ev lt WB)⁻¹

theorem repP_mem (WA WB : List ℕ) : repP WA WB ∈ co3P := by
  have ha := ev_mem co3P lt lt_mem WA
  have hb := ev_mem co3P lt lt_mem WB
  unfold repP
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

/-- Packed code of the representative. -/
@[expose] noncomputable def repC (WA WB : List ℕ) : ℕ :=
  mc (mc (mc (ev9 WA) (ev9 WB)) (ev9 (invW WA))) (ev9 (invW WB))

theorem repC_pr (WA WB : List ℕ) : PR (repC WA WB) (repP WA WB) := by
  have h := mc_pr (mc_pr (mc_pr (ev9_pr WA) (ev9_pr WB)) (ev9_pr (invW WA))) (ev9_pr (invW WB))
  rw [ev_invW, ev_invW] at h
  exact h

/-- Simultaneous powers of two packed codes: `[(g, g'), (g², g'²), …]`. -/
@[expose] noncomputable def pwl2 (cg cg2 : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => pwl2 cg cg2 n ++
      [(mc cg ((pwl2 cg cg2 n).getLastD (idC, idC)).1, mc cg2 ((pwl2 cg cg2 n).getLastD (idC, idC)).2)]

theorem pwl2_pr {g g2 : Equiv.Perm (Fin 276)} {cg cg2 : ℕ} (h : PR cg g) (h2 : PR cg2 g2) :
    ∀ n, (PR ((pwl2 cg cg2 n).getLastD (idC, idC)).1 (g ^ n) ∧
        PR ((pwl2 cg cg2 n).getLastD (idC, idC)).2 (g2 ^ n)) ∧
      ∀ p ∈ pwl2 cg cg2 n, ∃ e : ℕ, PR p.1 (g ^ e) ∧ PR p.2 (g2 ^ e) := by
  intro n
  induction n with
  | zero =>
    refine ⟨⟨?_, ?_⟩, by simp [pwl2]⟩
    · rw [pow_zero]; exact idC_pr
    · rw [pow_zero]; exact idC_pr
  | succ n ih =>
    have h1 : PR (mc cg ((pwl2 cg cg2 n).getLastD (idC, idC)).1) (g ^ (n + 1)) := by
      rw [pow_succ']; exact mc_pr h ih.1.1
    have h2' : PR (mc cg2 ((pwl2 cg cg2 n).getLastD (idC, idC)).2) (g2 ^ (n + 1)) := by
      rw [pow_succ']; exact mc_pr h2 ih.1.2
    have hlast : (pwl2 cg cg2 (n + 1)).getLastD (idC, idC) =
        (mc cg ((pwl2 cg cg2 n).getLastD (idC, idC)).1,
          mc cg2 ((pwl2 cg cg2 n).getLastD (idC, idC)).2) := by
      rw [pwl2, List.getLastD_concat]
    refine ⟨?_, ?_⟩
    · rw [hlast]; exact ⟨h1, h2'⟩
    · intro p hp
      simp only [pwl2, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ih.2 p hp
      · exact ⟨n + 1, h1, h2'⟩

/-- Packed power. -/
@[expose] noncomputable def pwN (cg : ℕ) : ℕ → ℕ
  | 0 => idC
  | e + 1 => mc cg (pwN cg e)

theorem pwN_pr {g : Equiv.Perm (Fin 276)} {cg : ℕ} (h : PR cg g) : ∀ e, PR (pwN cg e) (g ^ e) := by
  intro e
  induction e with
  | zero => simpa [pwN] using idC_pr
  | succ e ih => rw [pow_succ']; exact mc_pr h ih

end CFSG.LeanEval.Ore.Co3S
