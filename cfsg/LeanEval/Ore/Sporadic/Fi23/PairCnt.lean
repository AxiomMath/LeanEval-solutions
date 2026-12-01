module

public import LeanEval.Ore.Sporadic.Fi23.BigWitData

/-!
# Fi23 pair non-conjugacy by label counts: kernel-friendly chunked counts (Fi23-D, `hpair_input`)

`chunkW c e lo len` sums the weight (`label 1 ↦ 1`, `label 2 ↦ 100000`, `label 0 ↦ 0`) of
`lab q ((ev c)^[e] q)` over `q ∈ [lo, lo + len)` with a strict `Nat.rec` loop.  The 8 chunks
`[4096 j, …)` of `[0, 31671)` determine `cntF c e 1` and `cntF c e 2` (`prof_of_chunks`).
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open CFSG.LeanEval.Ore.CertKitBig Wit

/-- The sum `f 0 + … + f (m-1)`, as a structurally recursive function suited to kernel evaluation. -/
@[expose] def sumN (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => Nat.add (f i) ih) m

/-- `sumN` agrees with the `Finset` sum over `range m`. -/
theorem sumN_eq (m : ℕ) (f : ℕ → ℕ) : sumN m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [sumN]
  | succ m ih =>
    have : sumN (m + 1) f = Nat.add (f m) (sumN m f) := rfl
    rw [this, ih, Finset.sum_range_succ]; simp [Nat.add_comm]

/-- the label of `(q, g^e q)` -/
@[expose] def labE (c : List PA) (e q : ℕ) : ℕ :=
  Fi23Tab.fast.lab q ((fun z => Fi23Tab.fast.path.ev c z)^[e] q)

/-- The weight of a label: `1` for label `1`, `100000` for label `2`, `0` otherwise. -/
@[expose] def wt (l : ℕ) : ℕ := if l = 1 then 1 else if l = 2 then 100000 else 0

/-- The total label weight of the points in the window `[lo, lo+len)` for the code `c` and exponent `e`. -/
@[expose] def chunkW (c : List PA) (e lo len : ℕ) : ℕ := sumN len (fun i => wt (labE c e (lo + i)))

/-- The label count `cntF c e k` of a valid code is the number of points `q < 31671` with label `k`. -/
theorem cntF_eq_sum (c : List PA) (hv : Fi23Tab.fast.path.Valid c) (e k : ℕ) :
    Fi23Tab.fast.cntF c e k = ∑ q ∈ Finset.range 31671, if labE c e q = k then 1 else 0 := by
  classical
  rw [Fi23Tab.fast.cntF_eq hv e k]
  unfold labCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  have : Fi23Tab.fast.lab q (app (Fi23Tab.fast.path.perm c ^ e) q) = labE c e q := by
    unfold labE
    rw [iter_ev ⟨hv, rfl⟩ e q hq]
  simp only [this]

/-- A label count is at most `31671`. -/
theorem cntF_le (c : List PA) (hv : Fi23Tab.fast.path.Valid c) (e k : ℕ) :
    Fi23Tab.fast.cntF c e k ≤ 31671 := by
  rw [cntF_eq_sum c hv]
  calc _ ≤ ∑ q ∈ Finset.range 31671, 1 := Finset.sum_le_sum fun q _ => by split_ifs <;> simp
    _ = 31671 := by simp

/-- The weighted label sum over all points is `cntF c e 1 + 100000 * cntF c e 2`. -/
theorem wt_sum (c : List PA) (hv : Fi23Tab.fast.path.Valid c) (e : ℕ) :
    ∑ q ∈ Finset.range 31671, wt (labE c e q) =
      Fi23Tab.fast.cntF c e 1 + 100000 * Fi23Tab.fast.cntF c e 2 := by
  rw [cntF_eq_sum c hv, cntF_eq_sum c hv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold wt
  by_cases h1 : labE c e q = 1
  · simp [h1]
  · by_cases h2 : labE c e q = 2
    · simp [h2]
    · simp [h1, h2]

/-- The label counts of label `1` and `2` for a code are determined by the weights of the consecutive windows of size `4096`. -/
theorem prof_of_chunks (c : List PA) (e n1 n2 v0 v1 v2 v3 v4 v5 v6 v7 : ℕ)
    (h0 : chunkW c e 0 4096 = v0) (h1 : chunkW c e 4096 4096 = v1)
    (h2 : chunkW c e 8192 4096 = v2) (h3 : chunkW c e 12288 4096 = v3)
    (h4 : chunkW c e 16384 4096 = v4) (h5 : chunkW c e 20480 4096 = v5)
    (h6 : chunkW c e 24576 4096 = v6) (h7 : chunkW c e 28672 2999 = v7)
    (hs : v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 = n1 + 100000 * n2)
    (hn1 : n1 < 100000) (hv : Fi23Tab.fast.path.Valid c := by exact hvc _) :
    Fi23Tab.fast.cntF c e 1 = n1 ∧ Fi23Tab.fast.cntF c e 2 = n2 := by
  have hsplit : ∑ q ∈ Finset.range 31671, wt (labE c e q) =
      chunkW c e 0 4096 + chunkW c e 4096 4096 + chunkW c e 8192 4096 + chunkW c e 12288 4096 +
      chunkW c e 16384 4096 + chunkW c e 20480 4096 + chunkW c e 24576 4096 + chunkW c e 28672 2999 := by
    unfold chunkW
    simp only [sumN_eq]
    have key : ∀ (a b : ℕ) (g : ℕ → ℕ), ∑ i ∈ Finset.range (a + b), g i =
        ∑ i ∈ Finset.range a, g i + ∑ i ∈ Finset.range b, g (a + i) := fun a b g =>
      Finset.sum_range_add g a b
    have e1 : (31671 : ℕ) = 28672 + 2999 := rfl
    rw [e1, key 28672 2999]
    have e2 : (28672 : ℕ) = 24576 + 4096 := rfl
    rw [e2, key 24576 4096]
    have e3 : (24576 : ℕ) = 20480 + 4096 := rfl
    rw [e3, key 20480 4096]
    have e4 : (20480 : ℕ) = 16384 + 4096 := rfl
    rw [e4, key 16384 4096]
    have e5 : (16384 : ℕ) = 12288 + 4096 := rfl
    rw [e5, key 12288 4096]
    have e6 : (12288 : ℕ) = 8192 + 4096 := rfl
    rw [e6, key 8192 4096]
    have e7 : (8192 : ℕ) = 4096 + 4096 := rfl
    rw [e7, key 4096 4096]
    simp only [Nat.add_assoc, Nat.zero_add]
  rw [wt_sum c hv, h0, h1, h2, h3, h4, h5, h6, h7, hs] at hsplit
  have a1 := cntF_le c hv e 1
  have a2 := cntF_le c hv e 2
  omega

end CFSG.LeanEval.Ore.Fi23S.Asm
