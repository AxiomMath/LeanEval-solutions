module

public import LeanEval.Ore.Sporadic.FixKit.HNInst
public import LeanEval.Ore.Sporadic.HND.Model

/-!
# HN: pointwise evaluation of words through the Beneš nets of the HN FixKit instance
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.HND

open FixKit.HN CFSG.Sporadic.HNSchreier CFSG.KC.YModel.Sch CFSG.KC.YModel.Sem _root_.Ore.HNFix

theorem letter_eq_net {l : ℕ} (hl : l < 4) : letter l = netPerm 21 1140000 (L l) := (hL l hl).2.symm

theorem wordPerm_val {w : List ℕ} (hw : ∀ l ∈ w, l < 4) (x : X) :
    (wordPerm w x : ℕ) = compN 21 (w.map L) x.val := by
  have h : wordPerm w = ((w.map L).map (netPerm 21 1140000)).prod := by
    unfold wordPerm
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    exact letter_eq_net (hw l hl)
  rw [h]
  exact prod_apply (w.map L) (fun N hN => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hN
    exact (hL l (hw l hl)).1) x

/-- the four chain points (`baseX 0, 2, 19, 1`) -/
@[expose] def chainIdx : List ℕ := [baseIndex 0, baseIndex 2, baseIndex 19, baseIndex 1]

theorem eq_one_of_fix_four {g : Equiv.Perm X} (hg : g ∈ PH)
    (h0 : g (baseX 0) = baseX 0) (h1 : g (baseX 2) = baseX 2) (h2 : g (baseX 19) = baseX 19)
    (h3 : g (baseX 1) = baseX 1) : g = 1 := by
  obtain ⟨h, hh⟩ := jEquivP.surjective ⟨g, hg⟩
  have e : ∀ x : X, h • x = g x := fun x => by
    rw [← jEquivP_apply h x, hh]
  have h1' : h = 1 := by
    refine eq_one_of_fix_chain fun i hi => ?_
    rw [e]
    obtain ⟨c0, c1, c2, c3⟩ := chainPt_eq
    interval_cases i
    · rw [c0]; exact h0
    · rw [c1]; exact h1
    · rw [c2]; exact h2
    · rw [c3]; exact h3
  have := congrArg Subtype.val hh
  rw [h1', map_one] at this
  exact this.symm

theorem wordPerm_flatten (w : List ℕ) (m : ℕ) : wordPerm (List.replicate m w).flatten = wordPerm w ^ m := by
  induction m with
  | zero => simp [wordPerm]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, wordPerm, List.map_append, List.prod_append,
      ← wordPerm, ← wordPerm, ih, pow_succ']

theorem baseX_val (k : Fin 22) : (baseX k : ℕ) = baseIndex k := rfl

/-- repeat a word `m` times -/
@[expose] def rep (w : List ℕ) (m : ℕ) : List ℕ := (List.replicate m w).flatten

/-- Boolean check that the word fixes the four chain points -/
@[expose] noncomputable def fixesChain (w : List ℕ) : Bool :=
  chainIdx.all fun p => compN 21 (w.map L) p == p

theorem fix_pt {w : List ℕ} (hw : ∀ l ∈ w, l < 4) (k : Fin 22) :
    compN 21 (w.map L) (baseIndex k) = baseIndex k ↔ wordPerm w (baseX k) = baseX k := by
  rw [Fin.ext_iff, wordPerm_val hw]

theorem fixesChain_iff {w : List ℕ} :
    fixesChain w = true ↔ ∀ p ∈ chainIdx, compN 21 (w.map L) p = p := by
  simp [fixesChain]

theorem fixesChain_spec {w : List ℕ} (h : fixesChain w = true) :
    compN 21 (w.map L) (baseIndex 0) = baseIndex 0 ∧ compN 21 (w.map L) (baseIndex 2) = baseIndex 2 ∧
    compN 21 (w.map L) (baseIndex 19) = baseIndex 19 ∧ compN 21 (w.map L) (baseIndex 1) = baseIndex 1 := by
  have h' := fixesChain_iff.1 h
  refine ⟨h' _ ?_, h' _ ?_, h' _ ?_, h' _ ?_⟩ <;> simp [chainIdx]

theorem wordPH_eq_one_of_check {w : List ℕ} (hw : ∀ l ∈ w, l < 4) (h : fixesChain w = true) :
    CFSG.LeanEval.Ore.HNCls.wordPH w = 1 := by
  obtain ⟨c0, c2, c19, c1⟩ := fixesChain_spec h
  apply Subtype.ext
  exact eq_one_of_fix_four (CFSG.LeanEval.Ore.HNCls.wordPerm_mem w)
    ((fix_pt hw 0).1 c0) ((fix_pt hw 2).1 c2) ((fix_pt hw 19).1 c19) ((fix_pt hw 1).1 c1)

theorem fixesChain_of_eq_one {w : List ℕ} (hw : ∀ l ∈ w, l < 4)
    (h : CFSG.LeanEval.Ore.HNCls.wordPH w = 1) : fixesChain w = true := by
  have h1 : wordPerm w = 1 := congrArg Subtype.val h
  have key : ∀ k : Fin 22, compN 21 (w.map L) (baseIndex k) = baseIndex k := fun k =>
    (fix_pt hw k).2 (by rw [h1]; rfl)
  rw [fixesChain_iff]
  intro p hp
  simp only [chainIdx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact key 0
  · exact key 2
  · exact key 19
  · exact key 1

theorem wordPH_pow (w : List ℕ) (m : ℕ) :
    CFSG.LeanEval.Ore.HNCls.wordPH w ^ m = CFSG.LeanEval.Ore.HNCls.wordPH (rep w m) := by
  apply Subtype.ext
  show wordPerm w ^ m = wordPerm (List.replicate m w).flatten
  rw [wordPerm_flatten]

theorem rep_lt {w : List ℕ} (hw : ∀ l ∈ w, l < 4) (m : ℕ) : ∀ l ∈ rep w m, l < 4 := by
  intro l hl
  simp only [rep, List.mem_flatten, List.mem_replicate] at hl
  obtain ⟨u, ⟨_, rfl⟩, hu⟩ := hl
  exact hw l hu

/-- element order of a word from kernel checks on the four chain points -/
theorem orderOf_wordPH {w : List ℕ} (hw : ∀ l ∈ w, l < 4) {n : ℕ} (hn : 0 < n)
    (h1 : fixesChain (rep w n) = true)
    (h2 : ∀ m ∈ List.range n, 1 ≤ m → n % m = 0 → fixesChain (rep w m) = false) :
    orderOf (CFSG.LeanEval.Ore.HNCls.wordPH w) = n := by
  refine orderOf_eq_of_pow_and_pow_div_prime hn ?_ ?_
  · rw [wordPH_pow]; exact wordPH_eq_one_of_check (rep_lt hw n) h1
  · intro p hp hpd h
    obtain ⟨k, hk⟩ := hpd
    have hp2 := hp.two_le
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · omega
      · exact h0
    have hdiv : n / p = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    rw [hdiv, wordPH_pow] at h
    have h3 := fixesChain_of_eq_one (rep_lt hw k) h
    have := h2 k (List.mem_range.2 (by nlinarith)) hkpos (by rw [hk]; exact Nat.mul_mod_left p k)
    rw [h3] at this
    exact Bool.noConfusion this

/-! ### Orders from one pass over the orbits of the four chain points -/

/-- one application of the word to a point -/
@[expose] noncomputable def stepW (w : List ℕ) (x : ℕ) : ℕ := compN 21 (w.map L) x

/-- the orbit `[p, f p, f² p, …, fⁿ p]` -/
@[expose] def orbitList (f : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, p => [p]
  | n + 1, p => p :: orbitList f n (f p)

theorem orbitList_getD (f : ℕ → ℕ) : ∀ (n m p : ℕ), m ≤ n → (orbitList f n p).getD m 0 = f^[m] p
  | 0, 0, p, _ => rfl
  | 0, m + 1, p, h => by omega
  | n + 1, 0, p, _ => rfl
  | n + 1, m + 1, p, h => by
    rw [orbitList, List.getD_cons_succ, orbitList_getD f n m (f p) (by omega), Function.iterate_succ_apply]

theorem pow_val {w : List ℕ} (hw : ∀ l ∈ w, l < 4) (m : ℕ) (x : X) :
    (((wordPerm w) ^ m) x : ℕ) = (stepW w)^[m] x.val := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply]
    congr 1
    exact wordPerm_val hw x

/-- the check: orbits of the four chain points close up after `n` steps, and for every proper
divisor `m` of `n` some chain point is moved by `m` steps -/
@[expose] noncomputable def ordOK (w : List ℕ) (n : ℕ) : Bool :=
  (chainIdx.all fun p => (orbitList (stepW w) n p).getD n 0 == p) &&
  (List.range n).all fun m => !(decide (1 ≤ m) && decide (n % m = 0)) ||
    chainIdx.any fun p => (orbitList (stepW w) n p).getD m 0 != p

theorem ordOK_spec {w : List ℕ} {n : ℕ} (h : ordOK w n = true) :
    (∀ p ∈ chainIdx, (orbitList (stepW w) n p).getD n 0 = p) ∧
    (∀ m ∈ List.range n, 1 ≤ m → n % m = 0 →
      ∃ p ∈ chainIdx, (orbitList (stepW w) n p).getD m 0 ≠ p) := by
  unfold ordOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun p hp => ?_, fun m hm hm1 hmd => ?_⟩
  · have := List.all_eq_true.1 h1 p hp
    simpa using this
  · have := List.all_eq_true.1 h2 m hm
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      List.any_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at this
    rcases this with h | h
    · rcases h with h | h
      · exact absurd hm1 h
      · exact absurd hmd h
    · exact h

theorem pow_fix_iff {w : List ℕ} (hw : ∀ l ∈ w, l < 4) (m : ℕ) (k : Fin 22) :
    (wordPerm w ^ m) (baseX k) = baseX k ↔ (stepW w)^[m] (baseIndex k) = baseIndex k := by
  rw [Fin.ext_iff, pow_val hw]

theorem pow_eq_one_of_chain {w : List ℕ} (hw : ∀ l ∈ w, l < 4) {m : ℕ}
    (h : ∀ p ∈ chainIdx, (stepW w)^[m] p = p) :
    CFSG.LeanEval.Ore.HNCls.wordPH w ^ m = 1 := by
  apply Subtype.ext
  show wordPerm w ^ m = 1
  have hmem : wordPerm w ^ m ∈ PH := Subgroup.pow_mem _ (CFSG.LeanEval.Ore.HNCls.wordPerm_mem w) m
  exact eq_one_of_fix_four hmem
    ((pow_fix_iff hw m 0).2 (h _ (by simp [chainIdx])))
    ((pow_fix_iff hw m 2).2 (h _ (by simp [chainIdx])))
    ((pow_fix_iff hw m 19).2 (h _ (by simp [chainIdx])))
    ((pow_fix_iff hw m 1).2 (h _ (by simp [chainIdx])))

theorem moved_of_chain {w : List ℕ} (hw : ∀ l ∈ w, l < 4) {m : ℕ} {p : ℕ} (hp : p ∈ chainIdx)
    (h : (stepW w)^[m] p ≠ p) : CFSG.LeanEval.Ore.HNCls.wordPH w ^ m ≠ 1 := by
  intro h1
  have h2 : wordPerm w ^ m = 1 := congrArg Subtype.val h1
  simp only [chainIdx, List.mem_cons, List.not_mem_nil, or_false] at hp
  have key : ∀ k : Fin 22, (stepW w)^[m] (baseIndex k) = baseIndex k := fun k =>
    (pow_fix_iff hw m k).1 (by rw [h2]; rfl)
  rcases hp with rfl | rfl | rfl | rfl
  · exact h (key 0)
  · exact h (key 2)
  · exact h (key 19)
  · exact h (key 1)

theorem orderOf_of_ordOK {w : List ℕ} (hw : ∀ l ∈ w, l < 4) {n : ℕ} (hn : 0 < n)
    (h : ordOK w n = true) : orderOf (CFSG.LeanEval.Ore.HNCls.wordPH w) = n := by
  obtain ⟨h1, h2⟩ := ordOK_spec h
  refine orderOf_eq_of_pow_and_pow_div_prime hn ?_ ?_
  · refine pow_eq_one_of_chain hw fun p hp => ?_
    have := h1 p hp
    rwa [orbitList_getD _ n n p le_rfl] at this
  · intro p hp hpd hh
    obtain ⟨k, hk⟩ := hpd
    have hp2 := hp.two_le
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · omega
      · exact h0
    have hdiv : n / p = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    rw [hdiv] at hh
    obtain ⟨q, hq, hne⟩ := h2 k (List.mem_range.2 (by nlinarith)) hkpos
      (by rw [hk]; exact Nat.mul_mod_left p k)
    rw [orbitList_getD _ n k q (by nlinarith)] at hne
    exact moved_of_chain hw hq hne hh

end CFSG.LeanEval.Ore.HND
