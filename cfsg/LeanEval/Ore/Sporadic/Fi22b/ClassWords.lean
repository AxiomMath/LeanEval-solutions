module

public import LeanEval.Ore.Sporadic.Cert
public import LeanEval.Ore.Sporadic.Fi22b.Setup

/-!
# Fi22: representatives as commutators of words

`repP WA WB = ⁅ev WA, ev WB⁆` and its packed code `repC WA WB`.  The letters `0,1,2,3` are
`g0, g0⁻¹, g1, g1⁻¹` for the two strong generators `0, 1` of the corpus chain.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.Monster.B.Co2 CFSG.KS CFSG.KS.Raw
  CFSG.KS.Raw.Orb CFSG.KC.Enum CertificateChecks.KernelSpor CFSG.LeanEval.Ore.Sporadic

/-- The strong generators `0, 1` as permutations. -/
@[expose] noncomputable def sg (k : ℕ) : P := permOfArr 3510 fi22StrongArrs[k]!

theorem sg_mem (k : ℕ) (hk : k < 19) : sg k ∈ fi22P := by
  have h := fi22Chain.strong_get_mem_originalSubgroup hQ ⟨k, hk⟩
  have e : fi22Chain.strong.get ⟨k, hk⟩ = sg k := by
    rw [fi22Chain_strong_get, fi22StrongPerm, sg, fi22StrongArrs_get hk]
  rw [e] at h
  exact h

/-- The four letters `a, a⁻¹, b, b⁻¹`. -/
@[expose] def ltOf (a b : P) (k : ℕ) : P :=
  match k with
  | 0 => a
  | 1 => a⁻¹
  | 2 => b
  | _ => b⁻¹

theorem ltOf_xor (a b : P) (k : ℕ) : ltOf a b ((k ^^^ 1) % 4) = (ltOf a b (k % 4))⁻¹ := by
  have h1 : (k ^^^ 1) % 4 = (k % 4) ^^^ 1 := by
    have := Nat.xor_mod_two_pow (n := 2) (a := k) (b := 1)
    simpa using this
  rw [h1]
  have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [h, ltOf]

/-- The four letters `g0, g0⁻¹, g1, g1⁻¹`. -/
@[expose] noncomputable def lt (k : ℕ) : P := ltOf (sg 0) (sg 1) k

theorem lt_mem (k : ℕ) : lt k ∈ fi22P := by
  have h0 := sg_mem 0 (by norm_num)
  have h1 := sg_mem 1 (by norm_num)
  unfold lt ltOf
  split
  · exact h0
  · exact inv_mem h0
  · exact h1
  · exact inv_mem h1

/-- Packed codes of the four letters. -/
@[expose] noncomputable def gen9 (k : ℕ) : ℕ :=
  match k with
  | 0 => Fi22PC.S 0
  | 1 => Fi22PC.SI 0
  | 2 => Fi22PC.S 1
  | _ => Fi22PC.SI 1

theorem gen9_pr (k : ℕ) : PR (gen9 k) (lt k) := by
  have h0 := prep_PS Fi22X.bindsP Fi22X.permP (j := 0) (by norm_num)
  have h1 := prep_PS Fi22X.bindsP Fi22X.permP (j := 1) (by norm_num)
  unfold gen9 lt ltOf sg
  split
  · exact h0.1
  · exact h0.2
  · exact h1.1
  · exact h1.2

/-- Packed code of the word `w` (left to right). -/
@[expose] noncomputable def ev9 (w : List ℕ) : ℕ :=
  w.foldl (fun acc k => mc acc (gen9 (k % 4))) idC

theorem ev9_pr (w : List ℕ) : PR (ev9 w) (ev lt w) := by
  unfold ev9 ev
  suffices h : ∀ (w : List ℕ) (a : ℕ) (A : P), PR a A →
      PR (w.foldl (fun acc k => mc acc (gen9 (k % 4))) a)
        (w.foldl (fun acc k => acc * lt (k % 4)) A) by
    exact h w idC 1 idC_pr
  intro w
  induction w with
  | nil => intro a A h; exact h
  | cons k w ih => intro a A h; exact ih _ _ (mc_pr h (gen9_pr _))

theorem lt_xor (k : ℕ) : lt ((k ^^^ 1) % 4) = (lt (k % 4))⁻¹ := ltOf_xor _ _ k

theorem ev_eq_prod (w : List ℕ) (a : P) :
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
@[expose] noncomputable def repP (WA WB : List ℕ) : P :=
  ev lt WA * ev lt WB * (ev lt WA)⁻¹ * (ev lt WB)⁻¹

theorem repP_mem (WA WB : List ℕ) : repP WA WB ∈ fi22P := by
  have ha := ev_mem fi22P lt lt_mem WA
  have hb := ev_mem fi22P lt lt_mem WB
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

theorem pwl2_pr {g g2 : P} {cg cg2 : ℕ} (h : PR cg g) (h2 : PR cg2 g2) :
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

theorem pwN_pr {g : P} {cg : ℕ} (h : PR cg g) : ∀ e, PR (pwN cg e) (g ^ e) := by
  intro e
  induction e with
  | zero => simpa [pwN] using idC_pr
  | succ e ih => rw [pow_succ']; exact mc_pr h ih

end CFSG.LeanEval.Ore.Fi22S
