module

public import LeanEval.Ore.Sporadic.HNC2A.Pts
public import LeanEval.Ore.Sporadic.ONan.K.Rep

/-!
# HN, the block `C(2A)`: a permutation of `Fin N` from packed tables of width `w`
-/

public section

namespace CFSG.LeanEval.Ore.HNC2A

/-- `C, Ci` are mutually inverse maps of `Fin N` -/
@[expose] noncomputable def pOKw (w N C Ci : ℕ) : Bool :=
  (List.range N).all fun j => decide (rd w C j < N) && decide (rd w Ci j < N) &&
    decide (rd w C (rd w Ci j) = j) && decide (rd w Ci (rd w C j) = j)

theorem pOKw_spec {w N C Ci : ℕ} (h : pOKw w N C Ci = true) {j : ℕ} (hj : j < N) :
    rd w C j < N ∧ rd w Ci j < N ∧ rd w C (rd w Ci j) = j ∧ rd w Ci (rd w C j) = j := by
  unfold pOKw at h
  have := (List.all_eq_true.1 h) j (List.mem_range.2 hj)
  simpa [and_assoc] using this

/-- the permutation of `Fin N` with packed table `C` and inverse table `Ci` -/
@[expose] noncomputable def mkPermW {w N C Ci : ℕ} (h : pOKw w N C Ci = true) :
    Equiv.Perm (Fin N) where
  toFun j := ⟨rd w C j.val, (pOKw_spec h j.isLt).1⟩
  invFun j := ⟨rd w Ci j.val, (pOKw_spec h j.isLt).2.1⟩
  left_inv j := Fin.ext (by
    show rd w Ci (rd w C j.val) = j.val
    exact (pOKw_spec h j.isLt).2.2.2)
  right_inv j := Fin.ext (by
    show rd w C (rd w Ci j.val) = j.val
    exact (pOKw_spec h j.isLt).2.2.1)

theorem mkPermW_apply {w N C Ci : ℕ} (h : pOKw w N C Ci = true) (j : Fin N) :
    (mkPermW h j).val = rd w C j.val := rfl

theorem mkPermW_inv_apply {w N C Ci : ℕ} (h : pOKw w N C Ci = true) (j : Fin N) :
    ((mkPermW h)⁻¹ j).val = rd w Ci j.val := rfl

/-- the inverse of a word in the encoding of `evalG` -/
@[expose] def invE (w : List ℕ) : List ℕ := w.reverse.map fun l => l ^^^ 2

theorem evalG_invE {M : Type*} [Group M] (a b : M) (w : List ℕ) (hw : ∀ l ∈ w, l < 4) :
    evalG a b (invE w) = (evalG a b w)⁻¹ := by
  induction w with
  | nil => simp [invE, evalG]
  | cons l w ih =>
    have hl : l < 4 := hw l (by simp)
    have ih' := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have e : invE (l :: w) = invE w ++ [l ^^^ 2] := by simp [invE]
    have e2 : evalG a b (l :: w) = evalG a b [l] * evalG a b w := by
      simpa using evalG_append a b [l] w
    rw [e, evalG_append, ih', e2, mul_inv_rev]
    congr 1
    interval_cases l <;> simp [evalG]

theorem card_cent_le_conj {G : Type*} [Group G] [Finite G] (x u : G) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ Nat.card (Subgroup.centralizer ({u * x * u⁻¹} : Set G)) := by
  refine Nat.card_le_card_of_injective
    (fun c => ⟨u * c.1 * u⁻¹, ?_⟩) ?_
  · rw [Subgroup.mem_centralizer_iff]
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    have := (Subgroup.mem_centralizer_iff.1 c.2) x (Set.mem_singleton _)
    calc u * x * u⁻¹ * (u * c.1 * u⁻¹) = u * (x * c.1) * u⁻¹ := by group
      _ = u * (c.1 * x) * u⁻¹ := by rw [this]
      _ = _ := by group
  · intro c d h
    have := congrArg Subtype.val h
    simp only [mul_left_inj, mul_right_inj] at this
    exact Subtype.ext this

end CFSG.LeanEval.Ore.HNC2A
