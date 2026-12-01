module

public import LeanEval.Ore.Sporadic.HNK.Glue
public import LeanEval.Ore.Sporadic.HNCls.Interface
public import LeanEval.Ore.Sporadic.HND.Inputs
public import LeanEval.Ore.Sporadic.HNK.Checked

/-!
# HN chain scans: wiring into the `HND` statements (`repP`, `cTab`)
-/

public section

namespace CFSG.LeanEval.Ore.HNK

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls CFSG.LeanEval.Ore.HND

theorem wordPerm_eq_lp (rep : List ℕ) (hrep : ∀ l ∈ rep, l < 4) :
    Ore.HNFix.wordPerm rep = (rep.map lp).prod := by
  unfold Ore.HNFix.wordPerm
  congr 1
  apply List.map_congr_left
  intro l hl
  rw [lp_lt4 (hrep l hl)]; rfl

theorem iter_pt (F : Facts) (w : List ℕ) (hw : ∀ l ∈ w, l < 12) (p : ℕ) (hp : p < 1140000) :
    ∀ n : ℕ, (wA w)^[n] p < 1140000 ∧ (wprod w ^ n) (pt p) = pt ((wA w)^[n] p) := by
  intro n
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    obtain ⟨hb, he⟩ := ih
    have hstep := wA_wprod F w hw _ hb
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact wA_lt F w hw _ hb
    · rw [pow_succ', Equiv.Perm.mul_apply, he, Function.iterate_succ_apply']
      exact eq_pt_of_val hstep.symm

theorem wprod_pow_one (F : Facts) (w : List ℕ) (hw : ∀ l ∈ w, l < 12) (n : ℕ)
    (h0 : (wA w)^[n] 0 = 0) (h1 : (wA w)^[n] 1 = 1) (h3 : (wA w)^[n] 3 = 3) :
    wprod w ^ n = 1 := by
  obtain ⟨hreg, -, -⟩ := regular F
  apply hreg
  have f0 := (iter_pt F w hw 0 (by norm_num) n).2
  have f1 := (iter_pt F w hw 1 (by norm_num) n).2
  have f3 := (iter_pt F w hw 3 (by norm_num) n).2
  rw [h0, pt_zero] at f0
  rw [h1] at f1
  rw [h3] at f3
  exact mem_stb.2 ⟨mem_stb.2 ⟨mem_stb.2 ⟨Subgroup.pow_mem _ (wprod_mem w hw) n, f0⟩, f1⟩, f3⟩

/-- the base word `rwBase i` has order dividing `n`, from its action on the three base points -/
theorem base_pow_one (F : Facts) (i : Fin 54) (n : ℕ) (h0 : (wA (rwBase i))^[n] 0 = 0)
    (h1 : (wA (rwBase i))^[n] 1 = 1) (h3 : (wA (rwBase i))^[n] 3 = 3)
    (hlt : ∀ l ∈ rwBase i, l < 4) : (wordPH (rwBase i)) ^ n = 1 := by
  have := wprod_pow_one F (rwBase i) (fun l hl => lt_trans (hlt l hl) (by norm_num)) n h0 h1 h3
  apply Subtype.ext
  rw [Subgroup.coe_pow, coe_wordPH, wordPerm_eq_lp _ hlt]
  exact this

theorem cent_pow_le {G : Type*} [Group G] [Finite G] (g : G) (n k m : ℕ) (hn : g ^ n = 1)
    (hkm : n ∣ k * m - 1) (hk : 1 ≤ k * m) :
    Nat.card (Subgroup.centralizer ({g ^ k} : Set G)) ≤ Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  apply Nat.card_mono (Set.toFinite _)
  intro x hx
  have hx' : x * g ^ k = g ^ k * x := by
    simpa [Subgroup.mem_centralizer_iff, eq_comm] using hx
  have hg : g = (g ^ k) ^ m := by
    obtain ⟨t, ht⟩ := hkm
    have : k * m = 1 + n * t := by omega
    rw [← pow_mul, this, pow_add, pow_one, pow_mul, hn, one_pow, mul_one]
  have hc : x * (g ^ k) ^ m = (g ^ k) ^ m * x := by
    have := (Commute.pow_right (show Commute x (g ^ k) from hx') m)
    exact this
  rw [← hg] at hc
  simpa [Subgroup.mem_centralizer_iff, eq_comm] using hc

theorem wordPH_rep_pow (i : Fin 54) : wordPH (repW i) = wordPH (rwBase i) ^ rwK i := by
  apply Subtype.ext
  rw [coe_wordPH, repW, wordPerm_replicate]
  rfl

theorem repP_val (i : Fin 54) (hr : ∀ l ∈ repW i, l < 4) : (repP i).1 = wprod (repW i) := by
  unfold repP wprod
  rw [coe_wordPH, wordPerm_eq_lp _ hr]

/-- a scanned bound `c` for the representative word, discharged for `repP i` -/
theorem cent_of_scan_rep (i : Fin 54) (r : List ℕ) (hrw : r = repW i) (hr : ∀ l ∈ r, l < 4) {c : ℕ}
    (S : ∀ g : PH, g.1 = wprod r → Nat.card (Subgroup.centralizer {g}) ≤ c) :
    Nat.card (Subgroup.centralizer {repP i}) ≤ c := by
  subst hrw
  exact S _ (repP_val i hr)

/-- twin classes `g, g²` (odd order `n`, `2m ≡ 1`): the centraliser bound passes from `i` to `j` -/
theorem cent_twin (i j : Fin 54) (hb : rwBase j = rwBase i) (hki : rwK i = 1) (hkj : rwK j = 2)
    (n m : ℕ) (hpow : (wordPH (rwBase i)) ^ n = 1) (hm : n ∣ 2 * m - 1) (hm1 : 1 ≤ 2 * m)
    {c : ℕ} (h : Nat.card (Subgroup.centralizer {repP i}) ≤ c) :
    Nat.card (Subgroup.centralizer {repP j}) ≤ c := by
  have ei : repP i = wordPH (rwBase i) := by
    unfold repP; rw [wordPH_rep_pow, hki, pow_one]
  have ej : repP j = wordPH (rwBase i) ^ 2 := by
    unfold repP; rw [wordPH_rep_pow, hkj, hb]
  rw [ej]
  rw [ei] at h
  exact (cent_pow_le (wordPH (rwBase i)) n 2 m hpow hm hm1).trans h

theorem noconj_of_scan_rep (i j : Fin 54) (r1 r2 : List ℕ) (h1 : r1 = repW j) (h2 : r2 = repW i)
    (hr1 : ∀ l ∈ r1, l < 4) (hr2 : ∀ l ∈ r2, l < 4)
    (S : ∀ g1 g2 : PH, g1.1 = wprod r1 → g2.1 = wprod r2 → ¬ IsConj g1 g2) :
    ¬ IsConj (repP i) (repP j) := by
  subst h1; subst h2
  intro hc
  exact S (repP j) (repP i) (repP_val j hr1) (repP_val i hr2) hc.symm

/-! ### the Inputs2-shaped consequences, with the scan theorems as hypotheses -/

theorem repW_lt4 (i : Fin 54) : ∀ l ∈ repW i, l < 4 := by
  revert i; decide +kernel

theorem cent_final (i : Fin 54) {c : ℕ} (hc : c ≤ cTab i)
    (S : ∀ g : PH, g.1 = wprod (repW i) → Nat.card (Subgroup.centralizer {g}) ≤ c) :
    Nat.card (Subgroup.centralizer {repP i}) ≤ cTab i :=
  (cent_of_scan_rep i _ rfl (repW_lt4 i) S).trans hc

theorem cent_final_twin (i j : Fin 54) (hb : rwBase j = rwBase i) (hki : rwK i = 1) (hkj : rwK j = 2)
    (n m : ℕ) (hpow : (wordPH (rwBase i)) ^ n = 1) (hm : n ∣ 2 * m - 1) (hm1 : 1 ≤ 2 * m)
    {c : ℕ} (hc : c ≤ cTab j)
    (h : Nat.card (Subgroup.centralizer {repP i}) ≤ c) :
    Nat.card (Subgroup.centralizer {repP j}) ≤ cTab j :=
  (cent_twin i j hb hki hkj n m hpow hm hm1 h).trans hc

theorem noconj_final (i j : Fin 54)
    (S : ∀ g1 g2 : PH, g1.1 = wprod (repW j) → g2.1 = wprod (repW i) → ¬ IsConj g1 g2) :
    ¬ IsConj (repP i) (repP j) :=
  noconj_of_scan_rep i j _ _ rfl rfl (repW_lt4 j) (repW_lt4 i) S

/-- the twin data of the three odd twin pairs and `5c/5d`, checked by the kernel -/
theorem twin_data_19 : rwBase ⟨37, by norm_num⟩ = rwBase ⟨36, by norm_num⟩ ∧
    rwK ⟨36, by norm_num⟩ = 1 ∧ rwK ⟨37, by norm_num⟩ = 2 ∧ ordTabC ⟨36, by norm_num⟩ = 19 ∧
    viaBase ⟨36, by norm_num⟩ = true := by decide +kernel
theorem twin_data_15 : rwBase ⟨35, by norm_num⟩ = rwBase ⟨34, by norm_num⟩ ∧
    rwK ⟨34, by norm_num⟩ = 1 ∧ rwK ⟨35, by norm_num⟩ = 2 ∧ ordTabC ⟨34, by norm_num⟩ = 15 ∧
    viaBase ⟨34, by norm_num⟩ = true := by decide +kernel
theorem twin_data_5 : rwBase ⟨11, by norm_num⟩ = rwBase ⟨10, by norm_num⟩ ∧
    rwK ⟨10, by norm_num⟩ = 1 ∧ rwK ⟨11, by norm_num⟩ = 2 ∧ ordTabC ⟨10, by norm_num⟩ = 5 ∧
    viaBase ⟨10, by norm_num⟩ = true := by decide +kernel

theorem cTab_data : cTab ⟨10, by norm_num⟩ = 15000 ∧ cTab ⟨11, by norm_num⟩ = 15000 ∧
    cTab ⟨34, by norm_num⟩ = 30 ∧ cTab ⟨35, by norm_num⟩ = 30 ∧ cTab ⟨36, by norm_num⟩ = 19 ∧
    cTab ⟨37, by norm_num⟩ = 19 := by decide +kernel

theorem hlt_base (i : Fin 54) : ∀ l ∈ rwBase i, l < 4 := by
  revert i; decide +kernel

theorem base_ord_5c : (wordPH (rwBase ⟨10, by norm_num⟩)) ^ 5 = 1 :=
  base_pow_one facts ⟨10, by norm_num⟩ 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (hlt_base _)

theorem base_ord_15b : (wordPH (rwBase ⟨34, by norm_num⟩)) ^ 15 = 1 :=
  base_pow_one facts ⟨34, by norm_num⟩ 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (hlt_base _)

theorem base_ord_19a : (wordPH (rwBase ⟨36, by norm_num⟩)) ^ 19 = 1 :=
  base_pow_one facts ⟨36, by norm_num⟩ 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (hlt_base _)

/-- twin steps `5d`, `15c`, `19b` from `5c`, `15b`, `19a` -/
theorem hcent_5d_of (h : Nat.card (Subgroup.centralizer {repP ⟨10, by norm_num⟩}) ≤ 15000) :
    Nat.card (Subgroup.centralizer {repP ⟨11, by norm_num⟩}) ≤ cTab ⟨11, by norm_num⟩ :=
  cent_final_twin ⟨10, by norm_num⟩ ⟨11, by norm_num⟩ twin_data_5.1 twin_data_5.2.1 twin_data_5.2.2.1
    5 3 base_ord_5c (by norm_num) (by norm_num) (by rw [cTab_data.2.1]) h

theorem hcent_15c_of (h : Nat.card (Subgroup.centralizer {repP ⟨34, by norm_num⟩}) ≤ 30) :
    Nat.card (Subgroup.centralizer {repP ⟨35, by norm_num⟩}) ≤ cTab ⟨35, by norm_num⟩ :=
  cent_final_twin ⟨34, by norm_num⟩ ⟨35, by norm_num⟩ twin_data_15.1 twin_data_15.2.1
    twin_data_15.2.2.1 15 8 base_ord_15b (by norm_num) (by norm_num) (by rw [cTab_data.2.2.2.1]) h

theorem hcent_19b_of (h : Nat.card (Subgroup.centralizer {repP ⟨36, by norm_num⟩}) ≤ 19) :
    Nat.card (Subgroup.centralizer {repP ⟨37, by norm_num⟩}) ≤ cTab ⟨37, by norm_num⟩ :=
  cent_final_twin ⟨36, by norm_num⟩ ⟨37, by norm_num⟩ twin_data_19.1 twin_data_19.2.1
    twin_data_19.2.2.1 19 10 base_ord_19a (by norm_num) (by norm_num) (by rw [cTab_data.2.2.2.2.2]) h

end CFSG.LeanEval.Ore.HNK
