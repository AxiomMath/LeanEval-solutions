module

public import LeanEval.Ore.Sporadic.HNC2A.Emb
public import CFSG.Certificates.Kernel.Spor.RawOrbHead

/-!
# HN, the block `C(2A)`: Boolean checks for an embedded orbit

`l` is the list of the points (as numbers `< 1140000`), `CA, CB` the packed (`w`-bit) permutations by which `k1, k2` act.
-/

public section

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.KC.Enum CFSG.KS CFSG.KS.Raw

/-- digit `i` of `w`-bit packed data -/
@[expose] noncomputable def rd (w N i : ℕ) : ℕ := pg w (mask w) N i

@[expose] noncomputable def ltB (l : List ℕ) : Bool := l.all fun x => decide (x < 1140000)

/-- injectivity by a bitmask -/
@[expose] def injB : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, m => !m.testBit x && injB xs (m ||| (1 <<< x))

theorem injB_sound : ∀ (l : List ℕ) (m : ℕ), injB l m = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro m _; exact List.nodup_nil
  | cons x xs ih =>
    intro m h
    simp only [injB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    have hxs := ih _ h2
    refine List.nodup_cons.2 ⟨?_, hxs⟩
    intro hx
    -- every later element has its bit set in the mask
    have key : ∀ (ys : List ℕ) (m' : ℕ), injB ys m' = true → ∀ y ∈ ys, m'.testBit y = false := by
      intro ys
      induction ys with
      | nil => intro m' _ y hy; simp at hy
      | cons z zs ih2 =>
        intro m' h' y hy
        simp only [injB, Bool.and_eq_true, Bool.not_eq_true'] at h'
        obtain ⟨h1', h2'⟩ := h'
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact h1'
        · have := ih2 _ h2' y hy'
          rw [Nat.testBit_or] at this
          simp only [Bool.or_eq_false_iff] at this
          exact this.1
    have := key xs _ h2 x hx
    rw [Nat.testBit_or, Nat.testBit_shiftLeft] at this
    simp at this

/-- action check: for each `i`, the table `C` sends `i` to `j` with `evalW w (l i) = l j` -/
@[expose] noncomputable def actB (l : List ℕ) (w : List ℕ) (wd C : ℕ) : Bool :=
  (List.range l.length).all fun i =>
    decide (rd wd C i < l.length) && decide (evalW w (l.getD i 0) = l.getD (rd wd C i) 0)

theorem actB_sound {l : List ℕ} {w : List ℕ} {wd C : ℕ} (h : actB l w wd C = true) {i : ℕ}
    (hi : i < l.length) : rd wd C i < l.length ∧ evalW w (l.getD i 0) = l.getD (rd wd C i) 0 := by
  unfold actB at h
  have := (List.all_eq_true.1 h) i (List.mem_range.2 hi)
  simpa using this

/-- the central element fixes all points -/
@[expose] noncomputable def fixB (l : List ℕ) (w : List ℕ) : Bool :=
  l.all fun x => decide (evalW w x = x)

/-- `EmbData` from the Boolean checks -/
theorem embData_of {l : List ℕ} {wd CA CB : ℕ} (hlt : ltB l = true) (hinj : injB l 0 = true)
    (hA : actB l k1w wd CA = true) (hB : actB l k2w wd CB = true) :
    EmbData l.length (fun i => l.getD i 0) (rd wd CA) (rd wd CB) where
  lt := by
    intro i hi
    unfold ltB at hlt
    have := (List.all_eq_true.1 hlt) (l.getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
    simpa using this
  inj := by
    intro i hi j hj h
    have hn := injB_sound l 0 hinj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some] at h
    exact (List.Nodup.getElem_inj_iff hn).1 h
  t1 := fun i hi => actB_sound hA hi
  t2 := fun i hi => actB_sound hB hi

end CFSG.LeanEval.Ore.HNC2A
