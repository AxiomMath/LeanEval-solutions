module

public import LeanEval.Ore.Sporadic.Fi24Big.Orb24N
public import LeanEval.Ore.Sporadic.Fi24Big.BulkHyp

/-!
# Fi24' × CertKitBig: layered bitset forests

`bitsOf L` is the bitset of the list `L`.  A forest is given by BFS layers `Ls d` of entries `(v, j)`
(`act j v` is an earlier vertex); `Cum d` is the bitset of the representatives and of the vertices of
the layers `< d`.  `dead_of_layers`: if the representatives are not live then every point of `Cum D`
is not live.  `cover_of_subset`: if the survivor bitset is contained in `bitsOf A ||| Cum D` then every
survivor lies in `A` or in `Cum D`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- bitset of a list of naturals -/
@[expose] def bitsOf (L : List ℕ) : ℕ := L.foldl (fun a x => a ||| 2 ^ x) 0

theorem testBit_foldl_lor (L : List ℕ) (a x : ℕ) :
    (L.foldl (fun a x => a ||| 2 ^ x) a).testBit x = (a.testBit x || decide (x ∈ L)) := by
  induction L generalizing a with
  | nil => simp
  | cons y L ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases h : y = x
    · subst h; simp
    · have h' : ¬ x = y := fun e => h e.symm
      simp [h, h']

theorem testBit_bitsOf (L : List ℕ) (x : ℕ) : (bitsOf L).testBit x = decide (x ∈ L) := by
  unfold bitsOf; rw [testBit_foldl_lor]; simp

/-- one layer of a forest: every entry `(v, j)` has `act j v` among the earlier vertices `Cum` -/
@[expose] def layerGo (n nY : ℕ) (act : ℕ → ℕ → ℕ) (Cum : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (v, j) :: L => decide (v < n) && decide (j < nY) && Cum.testBit (act j v) &&
      layerGo n nY act Cum L

theorem layerGo_append (n nY : ℕ) (act : ℕ → ℕ → ℕ) (c : ℕ) (L1 L2 : List (ℕ × ℕ)) :
    layerGo n nY act c (L1 ++ L2) = (layerGo n nY act c L1 && layerGo n nY act c L2) := by
  induction L1 with
  | nil => simp [layerGo]
  | cons a L ih =>
    obtain ⟨v, j⟩ := a
    simp only [List.cons_append, layerGo, ih, Bool.and_assoc]

theorem layerGo_flatten (n nY : ℕ) (act : ℕ → ℕ → ℕ) (c : ℕ) (Ls : List (List (ℕ × ℕ))) :
    layerGo n nY act c Ls.flatten = Ls.all (layerGo n nY act c) := by
  induction Ls with
  | nil => simp [layerGo]
  | cons L Ls ih => rw [List.flatten_cons, layerGo_append, ih, List.all_cons]


theorem layerGo_dead {n : ℕ} {Gp : Subgroup (P n)} {g : P n} {i nY : ℕ} {act : ℕ → ℕ → ℕ}
    (hact : ∀ j < nY, ∃ σ ∈ Cset Gp g i, ∀ v < n, act j v = app σ v) {Cum : ℕ}
    (hCum : ∀ r, Cum.testBit r = true → ¬ Live Gp g i r) :
    ∀ L : List (ℕ × ℕ), layerGo n nY act Cum L = true → ∀ e ∈ L, ¬ Live Gp g i e.1 := by
  intro L
  induction L with
  | nil => intro _ e he; simp at he
  | cons a L ih =>
    obtain ⟨v, j⟩ := a
    intro h e he
    simp only [layerGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv, hj⟩, hb⟩, hrest⟩ := h
    rcases List.mem_cons.1 he with rfl | he
    · intro hl
      obtain ⟨σ, hσ, hσv⟩ := hact j hj
      obtain ⟨z, hz, hzi⟩ := hl
      apply hCum _ hb
      refine ⟨σ * z, ?_, ?_⟩
      · rw [mem_Cset] at hz hσ ⊢
        obtain ⟨hzG, hzc, hzfix⟩ := hz
        obtain ⟨hσG, hσc, hσfix⟩ := hσ
        refine ⟨Gp.mul_mem hσG hzG, ?_, fun k hk => ?_⟩
        · rw [mul_assoc, hzc, ← mul_assoc, hσc, mul_assoc]
        · rw [app_mul, hzfix k hk, hσfix k hk]
      · rw [app_mul, hzi, ← hσv v hv]
    · exact ih hrest e he

/-- layers: `Cum 0` is the bitset of the representatives, `Cum (d+1) = Cum d ||| bits (layer d)` -/
theorem dead_of_layers {n : ℕ} {Gp : Subgroup (P n)} {g : P n} {i nY : ℕ} {act : ℕ → ℕ → ℕ}
    (hact : ∀ j < nY, ∃ σ ∈ Cset Gp g i, ∀ v < n, act j v = app σ v) (R : List ℕ)
    (hRn : ∀ r ∈ R, ¬ Live Gp g i r) (Cum : ℕ → ℕ) (Ls : ℕ → List (ℕ × ℕ)) (D : ℕ)
    (h0 : Cum 0 = bitsOf R)
    (hstep : ∀ d < D, layerGo n nY act (Cum d) (Ls d) = true ∧
      Cum (d + 1) = Cum d ||| bitsOf ((Ls d).map Prod.fst)) :
    ∀ q, (Cum D).testBit q = true → ¬ Live Gp g i q := by
  have key : ∀ d ≤ D, ∀ q, (Cum d).testBit q = true → ¬ Live Gp g i q := by
    intro d
    induction d with
    | zero =>
      intro _ q hq
      rw [h0, testBit_bitsOf] at hq
      exact hRn q (of_decide_eq_true hq)
    | succ d ih =>
      intro hd q hq
      obtain ⟨hg, hc⟩ := hstep d (by omega)
      rw [hc, Nat.testBit_or, Bool.or_eq_true] at hq
      rcases hq with hq | hq
      · exact ih (by omega) q hq
      · rw [testBit_bitsOf] at hq
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 (of_decide_eq_true hq)
        exact layerGo_dead hact (ih (by omega)) _ hg e he
  exact key D le_rfl

/-- containment of the survivor bitset gives the cover -/
theorem cover_of_subset {S A V x : ℕ} {L : List ℕ} (hA : A = bitsOf L)
    (h : S &&& (A ||| V) = S) (hx : S.testBit x = true) : x ∈ L ∨ V.testBit x = true := by
  have h1 := congrArg (fun z => z.testBit x) h
  simp only [Nat.testBit_and, Nat.testBit_or, hx, Bool.true_and, hA, testBit_bitsOf] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
  · exact Or.inl (of_decide_eq_true h2)
  · exact Or.inr h2

end CFSG.LeanEval.Ore.Fi24S
