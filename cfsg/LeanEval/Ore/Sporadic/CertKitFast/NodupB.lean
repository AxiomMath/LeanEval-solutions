module

public import LeanEval.Ore.Sporadic.CertKitFast.Data

/-!
# CertKitFast: a linear-time `Nodup` check (bit mask) and `decompLevelB`
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast

/-- Duplicate-free test with a bit mask of the seen entries (linear in the length). -/
@[expose] def nodupB (l : List ℕ) : Bool :=
  (l.foldl (fun (p : Bool × ℕ) x => (p.1 && !(p.2.testBit x), p.2 ||| (1 <<< x))) (true, 0)).1

theorem testBit_or_shift (M x y : ℕ) : (M ||| (1 <<< x)).testBit y = (M.testBit y || decide (x = y)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem nodupB_aux (l : List ℕ) : ∀ (b : Bool) (M : ℕ) (S : List ℕ),
    (∀ x, M.testBit x = true ↔ x ∈ S) →
    (l.foldl (fun (p : Bool × ℕ) x => (p.1 && !(p.2.testBit x), p.2 ||| (1 <<< x))) (b, M)).1 = true →
    b = true ∧ l.Nodup ∧ ∀ x ∈ l, x ∉ S := by
  induction l with
  | nil => intro b M S _ h; simp at h; simp [h]
  | cons x l ih =>
    intro b M S hM h
    simp only [List.foldl_cons] at h
    have hS : ∀ y, (M ||| (1 <<< x)).testBit y = true ↔ y ∈ x :: S := by
      intro y
      rw [testBit_or_shift, Bool.or_eq_true, hM y, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact List.mem_cons_of_mem _ h
        · subst h; exact List.mem_cons_self
      · intro h
        rcases List.mem_cons.1 h with h | h
        · right; exact h.symm
        · left; exact h
    obtain ⟨hb, hnd, hnot⟩ := ih _ _ _ hS h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨hb1, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨fun hx => ?_, hnd⟩
      exact (hnot x hx) (List.mem_cons_self)
    · intro y hy hyS
      rcases List.mem_cons.1 hy with rfl | hy'
      · have := (hM y).2 hyS
        rw [this] at hb2
        exact Bool.noConfusion hb2
      · exact hnot y hy' (List.mem_cons_of_mem _ hyS)

theorem nodupB_sound {l : List ℕ} (h : nodupB l = true) : l.Nodup := by
  have := nodupB_aux l true 0 [] (by intro x; simp) h
  exact this.2.1

namespace CertData
variable (D : CertData)

@[expose] def decompLevelB (i : ℕ) : Bool :=
  (D.Olit.getD i [] == (D.TsLit.getD i []).map (fun t => D.E.dg t i)) &&
      nodupB ((D.TsLit.getD i []).map fun t => D.E.dg t i) &&
      (D.TsLit.getD i []).all fun t => (List.range i).all fun j => D.E.dg t j == j

theorem decompLevel_of_B (i : ℕ) (h : D.decompLevelB i = true) : D.decompLevel i = true := by
  unfold CertData.decompLevelB at h
  unfold CertData.decompLevel
  rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨h1, decide_eq_true (nodupB_sound h2)⟩, h3⟩

end CertData

end CFSG.LeanEval.Ore.CertKitFast
