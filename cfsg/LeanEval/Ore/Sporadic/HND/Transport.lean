module

public import LeanEval.Ore.Sporadic.HND.Comm13
public import LeanEval.Ore.Sporadic.HNData.Max
public import LeanEval.Ore.Sporadic.HN5b.Hcent

/-!
# HN: generic transport `JH → PH` for centraliser bounds and non-conjugacy

* `map_evalWord`: a homomorphism commutes with `evalWord`;
* `jEquivP_hGen`: the permutation of `hGen k i` is the `wordPerm` of its `ℕ`-translation (`toNatL`);
* `hcent_transport`: a centraliser bound for `r : JH` gives one for any `PH`-conjugate of `jEquivP r`
  (e.g. `repP i`);
* `hnc_transport`: non-conjugacy in `JH` gives non-conjugacy of `PH`-conjugates of the images.

Usage for the C(2B) block (`HNE/Export`): with `r := evalWord (fun i => hGen 4 i) w<cls>` and a conjugator
`y : PH` with `y * jEquivP r * y⁻¹ = repP ⟨i, _⟩`,
`hcent_C2B_<cls>` gives `HND.hcent_<cls>` via `hcent_transport (hcent_C2B_<cls>) y hy`, and
`hnc_C2B_<a>_<b>` gives `HND.hnc_<a>_<b>` via `hnc_transport (hnc_C2B_<a>_<b>) y y' hy hy'`.
`map_evalWord jEquivP.toMonoidHom` and `jEquivP_hGen` translate `r` to a word in `a0, a1`.
-/

public section

namespace CFSG.LeanEval.Ore.HND

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.HNCls

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

theorem map_evalWord {G H : Type*} [Group G] [Group H] (f : G →* H) (g : ℕ → G) (w : List ℤ) :
    f (evalWord g w) = evalWord (fun i => f (g i)) w := by
  induction w with
  | nil => simp [evalWord]
  | cons l w ih =>
    rw [evalWord_cons, map_mul, ih, evalWord_cons]
    congr 1
    unfold letterVal
    split_ifs <;> simp

theorem hWord_letters (k i : ℕ) :
    ∀ l ∈ CFSG.LeanEval.Ore.HNData.hWord k i, l = 1 ∨ l = 2 ∨ l = -2 := by
  intro l hl
  unfold CFSG.LeanEval.Ore.HNData.hWord at hl
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
  unfold CFSG.LeanEval.Ore.HNData.letterOf
  split_ifs <;> simp

/-- the permutation of the `i`-th generator of the `k`-th maximal subgroup, as a word in `a0, a1` -/
theorem jEquivP_hGen (k i : ℕ) :
    ((jEquivP (CFSG.LeanEval.Ore.HNData.hGen k i) : PH) : Equiv.Perm X)
      = Ore.HNFix.wordPerm ((CFSG.LeanEval.Ore.HNData.hWord k i).map toNatL) :=
  coe_jEquivP_evalWord _ (hWord_letters k i)

theorem isConj_of_conj_gen {H : Type*} [Group H] {x : H} (y : H) {s : H} (hy : y * x * y⁻¹ = s) :
    IsConj x s := isConj_iff.2 ⟨y, hy⟩

theorem isConj_JH_of_PH {r r' : JH} (h : IsConj (jEquivP r) (jEquivP r')) : IsConj r r' := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  obtain ⟨d, rfl⟩ := jEquivP.surjective c
  refine isConj_iff.2 ⟨d, jEquivP.injective ?_⟩
  simpa using hc

/-- `JH → PH`: centraliser bound for `r` gives one for any `PH`-conjugate `s` of `jEquivP r`
(e.g. `s = repP i`) -/
theorem hcent_transport {r : JH} {c : ℕ}
    (h : Nat.card (Subgroup.centralizer ({r} : Set JH)) ≤ c)
    {s : PH} (y : PH) (hy : y * jEquivP r * y⁻¹ = s) :
    Nat.card (Subgroup.centralizer ({s} : Set PH)) ≤ c := by
  have h2 := card_centralizer_equiv' (MulAut.conj y) (jEquivP r)
  have e2 : (MulAut.conj y) (jEquivP r) = s := by
    rw [← hy]; simp [MulAut.conj_apply]
  rw [e2] at h2
  rw [← h2, card_cent_transport]; exact h

/-- `JH → PH`: non-conjugacy transports along conjugators -/
theorem hnc_transport {r r' : JH} (h : ¬ IsConj r r') {s s' : PH} (y y' : PH)
    (hy : y * jEquivP r * y⁻¹ = s) (hy' : y' * jEquivP r' * y'⁻¹ = s') : ¬ IsConj s s' := by
  intro hc
  apply h
  apply isConj_JH_of_PH
  exact ((isConj_of_conj_gen y hy).trans hc).trans (isConj_of_conj_gen y' hy').symm

end CFSG.LeanEval.Ore.HND
