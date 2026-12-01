module

public import LeanEval.Ore.Sporadic.HS.Gens
public import LeanEval.Ore.Sporadic.HS.TE
public import LeanEval.Ore.Sporadic.HS.Data0
public import LeanEval.Ore.Sporadic.HS.DataL

/-!
# HS: validity of table elements built from the two generators
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

@[expose] def idTE : TE := ⟨idC, idC⟩

@[expose] def mulTE (x y : TE) : TE := ⟨compC x.F y.F, compC y.I x.I⟩

@[expose] def swapTE (x : TE) : TE := ⟨x.I, x.F⟩

@[expose] def ValidTE (e : TE) : Prop := ∃ g : G0, Act g e.F ∧ Act g⁻¹ e.I

theorem ValidTE.one : ValidTE idTE := ⟨1, Act.one, by rw [inv_one]; exact Act.one⟩

theorem ValidTE.mul {x y : TE} (hx : ValidTE x) (hy : ValidTE y) : ValidTE (mulTE x y) := by
  obtain ⟨g, hg, hgi⟩ := hx
  obtain ⟨h, hh, hhi⟩ := hy
  exact ⟨g * h, Act.mul hg hh, by rw [_root_.mul_inv_rev]; exact Act.mul hhi hgi⟩

theorem ValidTE.swap {x : TE} (hx : ValidTE x) : ValidTE (swapTE x) := by
  obtain ⟨g, hg, hgi⟩ := hx
  exact ⟨g⁻¹, hgi, by rw [inv_inv]; exact hg⟩

@[expose] def genTE : ℕ → TE
  | 0 => ⟨alphaC, alphaiC⟩
  | 1 => ⟨alphaiC, alphaC⟩
  | 2 => ⟨betaC, betaiC⟩
  | _ => ⟨betaiC, betaC⟩

theorem genTE_valid (z : ℕ) : ValidTE (genTE z) := by
  match z with
  | 0 => exact ⟨a D0, Act_a, Act_ai⟩
  | 1 => exact ⟨(a D0)⁻¹, Act_ai, by rw [inv_inv]; exact Act_a⟩
  | 2 => exact ⟨b D0, Act_b, Act_bi⟩
  | _ + 3 => exact ⟨(b D0)⁻¹, Act_bi, by rw [inv_inv]; exact Act_b⟩

@[expose] def wordTE (w : List ℕ) : TE := w.foldr (fun z acc => mulTE (genTE z) acc) idTE

theorem wordTE_valid (w : List ℕ) : ValidTE (wordTE w) := by
  induction w with
  | nil => exact ValidTE.one
  | cons z w ih => exact (genTE_valid z).mul ih

@[expose] def stepSLP (R : List TE) (ins : List ℕ) : List TE :=
  match ins with
  | [0, i, j, k] => R.set k (mulTE (R.getD i idTE) (R.getD j idTE))
  | [1, i, k] => R.set k (swapTE (R.getD i idTE))
  | _ => R

@[expose] def slpRegs : List TE :=
  PROG.foldl stepSLP ([genTE 0, genTE 2] ++ List.replicate 15 idTE)

@[expose] def SEL : List ℕ := [0, 1, 5, 7, 9, 11, 13, 15]

/-- The sixteen letters (even: group elements `R[sel j]`, odd: their inverses). -/
@[expose] def LETS : List TE :=
  SEL.flatMap fun r => [slpRegs.getD r idTE, swapTE (slpRegs.getD r idTE)]

theorem getD_valid {R : List TE} (hR : ∀ e ∈ R, ValidTE e) (i : ℕ) : ValidTE (R.getD i idTE) := by
  by_cases h : i < R.length
  · rw [List.getD_eq_getElem _ _ h]; exact hR _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; exact ValidTE.one

theorem stepSLP_valid {R : List TE} (hR : ∀ e ∈ R, ValidTE e) (ins : List ℕ) :
    ∀ e ∈ stepSLP R ins, ValidTE e := by
  intro e he
  unfold stepSLP at he
  split at he
  · rcases List.mem_or_eq_of_mem_set he with h | rfl
    · exact hR e h
    · exact (getD_valid hR _).mul (getD_valid hR _)
  · rcases List.mem_or_eq_of_mem_set he with h | rfl
    · exact hR e h
    · exact (getD_valid hR _).swap
  · exact hR e he

theorem foldl_step_valid (l : List (List ℕ)) : ∀ R : List TE, (∀ e ∈ R, ValidTE e) →
    ∀ e ∈ l.foldl stepSLP R, ValidTE e := by
  induction l with
  | nil => intro R hR; exact hR
  | cons ins l ih => intro R hR; exact ih _ (stepSLP_valid hR ins)

theorem slpRegs_valid : ∀ e ∈ slpRegs, ValidTE e := by
  apply foldl_step_valid
  intro e he
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_replicate] at he
  rcases he with (rfl | rfl) | ⟨-, rfl⟩
  · exact genTE_valid 0
  · exact genTE_valid 2
  · exact ValidTE.one

theorem lets_valid_gen (R : List TE) (hR : ∀ e ∈ R, ValidTE e) (sel : List ℕ) :
    ∀ e ∈ sel.flatMap (fun r => [R.getD r idTE, swapTE (R.getD r idTE)]), ValidTE e := by
  intro e he
  rw [List.mem_flatMap] at he
  obtain ⟨r, -, hr⟩ := he
  rw [List.mem_cons, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · exact getD_valid hR r
  · exact (getD_valid hR r).swap

theorem LETS_valid : ∀ e ∈ LETS, ValidTE e := lets_valid_gen slpRegs slpRegs_valid SEL

@[expose] def letsEq : Bool :=
  decide (LETS.length = 16) && decide (LETLIT.length = 16) &&
    (List.range 16).all fun l => (LETS.getD l TE0).beq (LETLIT.getD l TE0)

theorem LETLIT_valid (h : letsEq = true) : ∀ e ∈ LETLIT, ValidTE e := by
  intro e he
  unfold letsEq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 he
  have := TE.beq_eq.1 (h3 l (by omega))
  rw [List.getD_eq_getElem _ _ hl] at this
  rw [← this]
  apply LETS_valid
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- Local condition at node `k` of a Schreier tree. -/
@[expose] def treeCond (lets els : List TE) (par lab : List ℕ) (k : ℕ) : Bool :=
  decide (par.getD k 0 < k) && decide (lab.getD k 0 < lets.length) &&
    ((els.getD k TE0).beq (mulTE (lets.getD (lab.getD k 0) TE0) (els.getD (par.getD k 0) TE0)))

@[expose] def treeRange (lets els : List TE) (par lab : List ℕ) (lo n : ℕ) : Bool :=
  (List.range' lo n).all (treeCond lets els par lab)

theorem treeRange_spec {lets els : List TE} {par lab : List ℕ} {lo n k : ℕ}
    (h : treeRange lets els par lab lo n = true) (h1 : lo ≤ k) (h2 : k < lo + n) :
    treeCond lets els par lab k = true := by
  unfold treeRange at h
  rw [List.all_eq_true] at h
  exact h k (List.mem_range'_1.2 ⟨h1, h2⟩)

theorem tree_valid (lets els : List TE) (par lab : List ℕ) (hlets : ∀ e ∈ lets, ValidTE e)
    (h0 : els.getD 0 TE0 = idTE)
    (hk : ∀ k, 0 < k → k < els.length → treeCond lets els par lab k = true) :
    ∀ e ∈ els, ValidTE e := by
  have key : ∀ k, k < els.length → ValidTE (els.getD k TE0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk'
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [h0]; exact ValidTE.one
      · have := hk k hpos hk'
        simp only [treeCond, Bool.and_eq_true, decide_eq_true_eq, TE.beq_eq] at this
        obtain ⟨⟨hp, hl⟩, he⟩ := this
        rw [he]
        refine ValidTE.mul ?_ (ih _ hp (by omega))
        apply hlets
        rw [List.getD_eq_getElem _ _ hl]
        exact List.getElem_mem hl
  intro e he
  obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.1 he
  have := key k hk'
  rwa [List.getD_eq_getElem _ _ hk'] at this

end CFSG.LeanEval.Ore.HS
