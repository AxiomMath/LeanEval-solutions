module

public import LeanEval.Ore.Sporadic.Fi23.Tab.Inst
public import LeanEval.Ore.Sporadic.Fi23.BigFinal

/-!
# Fi23 × CertKitBig: Boolean checkers for the per-class witness data (Fi23-D)

For the fast tables `Fi23Tab.fast` (`T := Fi23Tab.fast`), a class representative `cs` (sifted path code),
commutator witnesses `xs`, `ys` and an order `o`:

* `chkValid`: all letters of a code are valid (`level < 6`, `node < CNT level`);
* `chkBase cs xs ys`: `ev cs j = ev (commCode xs ys) j` for the six base points (`hbase` of `fi23_ore_v2`);
* `chkOrd cs o mv`: `hord` of `fi23_ore_v2` (`mv` lists, for every prime `p ∣ o`, a base point moved by
  the `o/p`-th power).
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig CFSG.KD.Fi23K CFSG.KC.Fi23K

@[expose] def chkValid (x : List PA) : Bool :=
  x.all (fun a => decide (a.2.1 < 6) && decide (a.2.2 < CNT a.2.1))

theorem chkValid_sound {x : List PA} (h : chkValid x = true) : Fi23Tab.fast.path.Valid x := by
  intro a ha
  unfold chkValid at h
  rw [List.all_eq_true] at h
  have := h a ha
  exact (by simpa using this : a.2.1 < 6 ∧ a.2.2 < CNT a.2.1)

@[expose] def chkBase (cs xs ys : List PA) : Bool :=
  (List.range 6).all (fun j => Fi23Tab.fast.path.ev cs j == Fi23Tab.fast.path.ev (commCode xs ys) j)

theorem chkBase_sound {cs xs ys : List PA} (h : chkBase cs xs ys = true) :
    ∀ j < 6, Fi23Tab.fast.path.ev cs j = Fi23Tab.fast.path.ev (commCode xs ys) j := by
  intro j hj
  unfold chkBase at h
  rw [List.all_eq_true] at h
  simpa using h j (List.mem_range.2 hj)

@[expose] def chkOrd (cs : List PA) (o : ℕ) (mv : List (ℕ × ℕ)) : Bool :=
  decide (0 < o) &&
  (List.range 6).all (fun j => (fun z => Fi23Tab.fast.path.ev cs z)^[o] j == j) &&
  (Nat.primeFactorsList o).all (fun p => mv.any (fun q =>
    q.1 == p && decide (q.2 < 6) && ((fun z => Fi23Tab.fast.path.ev cs z)^[o / p] q.2 != q.2)))

theorem chkOrd_sound {cs : List PA} {o : ℕ} {mv : List (ℕ × ℕ)} (h : chkOrd cs o mv = true) :
    0 < o ∧ (∀ j < 6, (fun z => Fi23Tab.fast.path.ev cs z)^[o] j = j) ∧
      ∀ p ∈ Nat.primeFactorsList o, ∃ j < 6, (fun z => Fi23Tab.fast.path.ev cs z)^[o / p] j ≠ j := by
  unfold chkOrd at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨h0, fun j hj => ?_, fun p hp => ?_⟩
  · simpa using h1 j (List.mem_range.2 hj)
  · have h3 := h2 p hp
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h3
    obtain ⟨q, _, ⟨hq1, hq2⟩, hq3⟩ := h3
    exact ⟨q.2, hq2, hq3⟩

@[expose] def chkNe (cs : List PA) : Bool :=
  (List.range 6).any (fun j => Fi23Tab.fast.path.ev cs j != j)

theorem chkNe_sound {cs : List PA} (h : chkNe cs = true) :
    ∃ p < 31671, Fi23Tab.fast.path.ev cs p ≠ p := by
  unfold chkNe at h
  rw [List.any_eq_true] at h
  obtain ⟨j, hj, hne⟩ := h
  have hj' := List.mem_range.1 hj
  exact ⟨j, by omega, by simpa using hne⟩

/-- forcing-table check: `frc i = some (e, j)` means `j < i` and the `e`-th power of `cs` maps `j` to `i` -/
@[expose] def chkFrc (cs : List PA) (frc : ℕ → Option (ℕ × ℕ)) : Bool :=
  (List.range 6).all (fun i => match frc i with
    | none => true
    | some (e, j) => decide (j < i) && ((fun z => Fi23Tab.fast.path.ev cs z)^[e] j == i))

theorem chkFrc_sound {cs : List PA} {frc : ℕ → Option (ℕ × ℕ)} (hv : Fi23Tab.fast.path.Valid cs)
    (h : chkFrc cs frc = true) :
    ∀ i < 6, ∀ e j, frc i = some (e, j) →
      j < i ∧ app (Fi23Tab.fast.path.perm cs ^ e) j = i := by
  intro i hi e j hij
  unfold chkFrc at h
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.2 hi)
  rw [hij] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  refine ⟨this.1, ?_⟩
  rw [← iter_ev ⟨hv, rfl⟩ e j (by omega)]
  exact this.2

end CFSG.LeanEval.Ore.Fi23S
