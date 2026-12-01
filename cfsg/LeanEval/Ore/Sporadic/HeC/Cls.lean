module

public import LeanEval.Ore.Sporadic.CertKitBig.Forced
public import LeanEval.Ore.Sporadic.CertKitBig.Assembly

/-!
# CertKitBig: kernel-checkable form of the centraliser-search hypothesis `hcls` (any `n`, `m`)

`okT` is the Boolean form of `dg t i ∈ A i ∨ condK i [] t = false ∨ sub (m - 1 - i) (i + 1) t = 0`;
`okRange` checks the level-`i` candidates `[(false, i, k)]`, `lo ≤ k < hi`; `all_of_chunks` glues chunks of a
full level; `okForced` checks a (short) candidate list of a forced level.  `hcls_of` assembles the levels.
(Generalised from `Fi24Big/Cls.lean`.)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.HeC

open Equiv CFSG.LeanEval.Ore.CertKitBig

variable {n m : ℕ}

@[expose] def okT (c : Cfg n m (List PA)) (A : List ℕ) (i : ℕ) (t : List PA) : Bool :=
  A.any (fun a => Nat.beq a (c.E.dg t i)) || !c.condK i c.E.idC t ||
    Nat.beq (c.sub (m - 1 - i) (i + 1) t) 0

theorem okT_spec {c : Cfg n m (List PA)} {A : List ℕ} {i : ℕ} {t : List PA}
    (h : okT c A i t = true) :
    c.E.dg t i ∈ A ∨ c.condK i c.E.idC t = false ∨ c.sub (m - 1 - i) (i + 1) t = 0 := by
  unfold okT at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Nat.beq_eq] at h
  rcases h with (⟨a, ha, hb⟩ | h) | h
  · left; rw [← hb]; exact ha
  · right; left; exact h
  · right; right; exact h

/-- the Boolean `P` on `lo ≤ k < hi` -/
@[expose] def rangeOK (P : ℕ → Bool) (lo hi : ℕ) : Bool := (List.range' lo (hi - lo)).all P

/-- candidates `[(false, i, k)]`, `lo ≤ k < hi` of a full level -/
@[expose] def okRange (c : Cfg n m (List PA)) (A : List ℕ) (i lo hi : ℕ) : Bool :=
  rangeOK (fun k => okT c A i [(false, i, k)]) lo hi

/-- a (short) candidate list -/
@[expose] def okForced (c : Cfg n m (List PA)) (A : List ℕ) (i : ℕ) (ts : List (List PA)) : Bool :=
  ts.all fun t => okT c A i t

theorem okForced_spec {c : Cfg n m (List PA)} {A : List ℕ} {i : ℕ} {ts : List (List PA)}
    (h : okForced c A i ts = true) : ∀ t ∈ ts, okT c A i t = true := by
  unfold okForced at h
  exact List.all_eq_true.1 h

/-- glue the chunks `[jL, min ((j+1)L, N))`, `j < q`, of a range of `N` points -/
theorem all_of_chunks (P : ℕ → Bool) (L q N : ℕ) (hN : N ≤ q * L) (hL : 0 < L)
    (h : ∀ j < q, rangeOK P (j * L) (min ((j + 1) * L) N) = true) : ∀ k < N, P k = true := by
  intro k hk
  have hj : k / L < q := by
    rw [Nat.div_lt_iff_lt_mul hL]; omega
  refine List.all_eq_true.1 (h (k / L) hj) k ?_
  rw [List.mem_range']
  have h1 : k / L * L ≤ k := Nat.div_mul_le_self k L
  have h2 : k < (k / L + 1) * L := by
    rw [Nat.add_mul]; have := Nat.lt_div_mul_add (a := k) hL; omega
  refine ⟨k - k / L * L, ?_, ?_⟩
  · omega
  · omega

/-- the candidates of an unforced level are the nodes `[(false, i, k)]`, `k < cnt i` -/
theorem Ts_unforced {Gp : Subgroup (P n)} (D : PathData n m Gp) (cs : List PA)
    (frc : ℕ → Option (ℕ × ℕ)) (pos : ℕ → ℕ → ℕ) {i : ℕ} (hf : frc i = none) (x : List PA) :
    ∀ t ∈ forcedTs D cs frc pos i x, ∃ k < D.cnt i, t = [(false, i, k)] := by
  intro t ht
  unfold forcedTs at ht
  rw [hf] at ht
  simp only [Option.elim] at ht
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
  exact ⟨k, List.mem_range.1 hk, rfl⟩

theorem okRange_spec {c : Cfg n m (List PA)} {A : List ℕ} {i lo hi : ℕ}
    (h : okRange c A i lo hi = true) : ∀ k, lo ≤ k → k < hi → okT c A i [(false, i, k)] = true := by
  intro k hlo hhi
  unfold okRange rangeOK at h
  exact List.all_eq_true.1 h k (List.mem_range'.2 ⟨k - lo, by omega, by omega⟩)

/-- an unforced level checked by one `okRange` over all nodes -/
theorem lvl_unforced {Gp : Subgroup (P n)} (D : PathData n m Gp) (cs : List PA)
    (frc : ℕ → Option (ℕ × ℕ)) (pos : ℕ → ℕ → ℕ) (c : Cfg n m (List PA)) (A : List ℕ) {i : ℕ}
    (hf : frc i = none) (hr : okRange c A i 0 (D.cnt i) = true) :
    ∀ t ∈ forcedTs D cs frc pos i [], okT c A i t = true := by
  intro t ht
  obtain ⟨k, hk, rfl⟩ := Ts_unforced D cs frc pos hf [] t ht
  exact okRange_spec hr k (Nat.zero_le _) hk

/-- an unforced level from a check of all nodes (e.g. glued from chunks) -/
theorem lvl_unforced_all {Gp : Subgroup (P n)} (D : PathData n m Gp) (cs : List PA)
    (frc : ℕ → Option (ℕ × ℕ)) (pos : ℕ → ℕ → ℕ) (c : Cfg n m (List PA)) (A : List ℕ) {i : ℕ}
    (hf : frc i = none) (hr : ∀ k < D.cnt i, okT c A i [(false, i, k)] = true) :
    ∀ t ∈ forcedTs D cs frc pos i [], okT c A i t = true := by
  intro t ht
  obtain ⟨k, hk, rfl⟩ := Ts_unforced D cs frc pos hf [] t ht
  exact hr k hk

/-- `hcls` from the per-level checks -/
theorem hcls_of (c : Cfg n m (List PA)) (A : ℕ → List ℕ)
    (h : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, okT c (A i) i t = true) :
    ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0 :=
  fun i hi t ht => okT_spec (h i hi t ht)

end CFSG.LeanEval.Ore.HeC
