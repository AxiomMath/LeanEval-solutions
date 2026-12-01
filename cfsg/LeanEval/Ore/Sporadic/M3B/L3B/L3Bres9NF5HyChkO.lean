module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkO0
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkO1
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkO2
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkO3
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkO4
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkO5
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkO6
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkO7

/-!
# Hy certificate: the orbit tree of `v0` (5120 vectors), assembled from the chunks `HyChkO0..7`

`nodup_of_sorted_perm`: a list is duplicate-free if some index list `p` lists it in strictly
increasing order.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.M3B.N3 (mm)

theorem lt_of_chain_lt {N : ℕ} {f : ℕ → ℕ} (h : ∀ i < N, i + 1 < N → f i < f (i + 1)) :
    ∀ a b, a < b → b < N → f a < f b := by
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact h a (by omega) hb
  | succ b hab ih => exact (ih (by omega)).trans (h b (by omega) hb)

/-- A list `l` of length `N` is duplicate-free if an index list `p` (entries `< N`) lists it in
strictly increasing order. -/
theorem nodup_of_sorted_perm (l p : List ℕ) (N : ℕ) (hl : l.length = N)
    (hp : ∀ i < N, p.getD i 0 < N)
    (hs : ∀ i < N, i + 1 < N → l.getD (p.getD i 0) 0 < l.getD (p.getD (i + 1) 0) 0) :
    l.Nodup := by
  have mono := lt_of_chain_lt (f := fun i => l.getD (p.getD i 0) 0) hs
  have key : ∀ a b : Fin N, l.getD (p.getD a 0) 0 = l.getD (p.getD b 0) 0 → a = b := by
    intro a b h
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with h3 | h3
    · exact absurd h (ne_of_lt (mono a b h3 b.2))
    · exact absurd h (ne_of_gt (mono b a h3 a.2))
  let σ : Fin N → Fin N := fun i => ⟨p.getD i 0, hp i i.2⟩
  have hσ : Function.Injective σ := by
    intro a b h
    have h' : p.getD a 0 = p.getD b 0 := congrArg Fin.val h
    exact key a b (by rw [h'])
  have hσs : Function.Surjective σ := Finite.injective_iff_surjective.1 hσ
  rw [List.nodup_iff_injective_get]
  intro i j hij
  obtain ⟨a, ha⟩ := hσs ⟨i, hl ▸ i.2⟩
  obtain ⟨b, hb⟩ := hσs ⟨j, hl ▸ j.2⟩
  have hai : p.getD a 0 = i := congrArg Fin.val ha
  have hbj : p.getD b 0 = j := congrArg Fin.val hb
  have hfa : l.getD (p.getD a 0) 0 = l.get i := by
    rw [hai, List.getD_eq_getElem _ _ i.2, List.get_eq_getElem]
  have hfb : l.getD (p.getD b 0) 0 = l.get j := by
    rw [hbj, List.getD_eq_getElem _ _ j.2, List.get_eq_getElem]
  have hab : a = b := key a b (by rw [hfa, hfb, hij])
  apply Fin.ext
  rw [← hai, ← hbj, hab]

theorem oList_length : oList.length = 5120 := by decide +kernel

theorem oList_root : oList.getD 0 0 = cV0 := by decide +kernel

theorem otree_steps (n : ℕ) (hn : n < 5120) (h0 : 0 < n) : oPar.getD n 0 < n ∧
    oLab.getD n 0 < 6 ∧
      oList.getD n 0 = mm (cHL.getD (oLab.getD n 0) 0) (oList.getD (oPar.getD n 0) 0) := by
  by_cases hc0 : n < 640
  · have e : 0 + (n - 0) = n := by omega
    have := otree_step_0 (n - 0) (by omega) (by omega)
    rw [e] at this
    exact this
  by_cases hc1 : n < 1280
  · have e : 640 + (n - 640) = n := by omega
    have := otree_step_1 (n - 640) (by omega) (by omega)
    rw [e] at this
    exact this
  by_cases hc2 : n < 1920
  · have e : 1280 + (n - 1280) = n := by omega
    have := otree_step_2 (n - 1280) (by omega) (by omega)
    rw [e] at this
    exact this
  by_cases hc3 : n < 2560
  · have e : 1920 + (n - 1920) = n := by omega
    have := otree_step_3 (n - 1920) (by omega) (by omega)
    rw [e] at this
    exact this
  by_cases hc4 : n < 3200
  · have e : 2560 + (n - 2560) = n := by omega
    have := otree_step_4 (n - 2560) (by omega) (by omega)
    rw [e] at this
    exact this
  by_cases hc5 : n < 3840
  · have e : 3200 + (n - 3200) = n := by omega
    have := otree_step_5 (n - 3200) (by omega) (by omega)
    rw [e] at this
    exact this
  by_cases hc6 : n < 4480
  · have e : 3840 + (n - 3840) = n := by omega
    have := otree_step_6 (n - 3840) (by omega) (by omega)
    rw [e] at this
    exact this
  · have e : 4480 + (n - 4480) = n := by omega
    have := otree_step_7 (n - 4480) (by omega) (by omega)
    rw [e] at this
    exact this

theorem oprm_steps (i : ℕ) (hi : i < 5120) : oPrm.getD i 0 < 5120 ∧ (i + 1 < 5120 →
    oList.getD (oPrm.getD i 0) 0 < oList.getD (oPrm.getD (i + 1) 0) 0) := by
  by_cases hc0 : i < 640
  · have e : 0 + (i - 0) = i := by omega
    have := oprm_step_0 (i - 0) (by omega)
    rw [e] at this
    exact this
  by_cases hc1 : i < 1280
  · have e : 640 + (i - 640) = i := by omega
    have := oprm_step_1 (i - 640) (by omega)
    rw [e] at this
    exact this
  by_cases hc2 : i < 1920
  · have e : 1280 + (i - 1280) = i := by omega
    have := oprm_step_2 (i - 1280) (by omega)
    rw [e] at this
    exact this
  by_cases hc3 : i < 2560
  · have e : 1920 + (i - 1920) = i := by omega
    have := oprm_step_3 (i - 1920) (by omega)
    rw [e] at this
    exact this
  by_cases hc4 : i < 3200
  · have e : 2560 + (i - 2560) = i := by omega
    have := oprm_step_4 (i - 2560) (by omega)
    rw [e] at this
    exact this
  by_cases hc5 : i < 3840
  · have e : 3200 + (i - 3200) = i := by omega
    have := oprm_step_5 (i - 3200) (by omega)
    rw [e] at this
    exact this
  by_cases hc6 : i < 4480
  · have e : 3840 + (i - 3840) = i := by omega
    have := oprm_step_6 (i - 3840) (by omega)
    rw [e] at this
    exact this
  · have e : 4480 + (i - 4480) = i := by omega
    have := oprm_step_7 (i - 4480) (by omega)
    rw [e] at this
    exact this

theorem otree_ok : oList.length = 5120 ∧ oList.getD 0 0 = cV0 ∧
    (∀ n < 5120, 0 < n → oPar.getD n 0 < n ∧ oLab.getD n 0 < 6 ∧
      oList.getD n 0 = mm (cHL.getD (oLab.getD n 0) 0) (oList.getD (oPar.getD n 0) 0)) ∧
    oList.Nodup :=
  ⟨oList_length, oList_root, otree_steps,
    nodup_of_sorted_perm oList oPrm 5120 oList_length (fun i hi => (oprm_steps i hi).1)
      (fun i hi h => (oprm_steps i hi).2 h)⟩

end CFSG.LeanEval.Ore.M
