module

public import LeanEval.Ore.Sporadic.ONan.K.Main
public import LeanEval.Ore.Sporadic.ONanD.RepWord
public import LeanEval.Ore.Sporadic.ONanD.HCertData

/-!
# O'Nan: conjugacy of the `H`-class representatives to the O'Nan representatives

`ONK.onan_H_classes` gives 25 representatives `gw (hWord m)` of the classes of `H`; `conjW m` conjugates
the `m`-th into `rep (fuseI m)`.  Equality of two words in `J` is tested on the three base points
`0, 2, 4` of the corpus chain.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.ONanD

open CFSG.Sporadic.ON CFSG.Sporadic.ON.Native CFSG.Sporadic.Th CFSG.LeanEval.Ore.ONK

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem fix_base (g : J) (h0 : idx nPts g 0 = 0) (h2 : idx nPts g 2 = 2) (h4 : idx nPts g 4 = 4) :
    g = 1 := by
  have c := chain_facts'
  have hb0 : chainBase[0]! = 0 := chainBase_zero
  have hb1 : chainBase[1]! = 2 := rfl
  have hb2 : chainBase[2]! = 4 := rfl
  have m1 : g ∈ lvl 1 := (c.2.1 0 (by rw [chainBase_size]; norm_num) g (mem_lvl_zero g)).1
    (by rw [hb0]; exact h0)
  have m2 : g ∈ lvl 2 := (c.2.1 1 (by rw [chainBase_size]; norm_num) g m1).1 (by rw [hb1]; exact h2)
  have m3 : g ∈ lvl 3 := (c.2.1 2 (by rw [chainBase_size]; norm_num) g m2).1 (by rw [hb2]; exact h4)
  have hc := c.2.2 3 (by rw [chainBase_size])
  rw [chainBase_size] at hc
  simp only [Finset.Ico_self, Finset.prod_empty] at hc
  have : Subsingleton (lvl 3) := Nat.card_eq_one_iff_unique.1 hc |>.1
  exact congrArg Subtype.val (Subsingleton.elim (⟨g, m3⟩ : lvl 3) 1)

theorem gw_eq_of_base (u v : List ℕ) (h : ∀ p ∈ ([0, 2, 4] : List ℕ), wap u p = wap v p) :
    gw u = gw v := by
  have key : ∀ p ∈ ([0, 2, 4] : List ℕ), idx nPts ((gw v)⁻¹ * gw u) p = p := by
    intro p hp
    have hpl : p < nPts := by
      rcases (by simpa using hp : p = 0 ∨ p = 2 ∨ p = 4) with rfl | rfl | rfl <;> decide
    calc idx nPts ((gw v)⁻¹ * gw u) p = idx nPts (gw v)⁻¹ (idx nPts (gw u) p) := idx_mul _ _ _
      _ = idx nPts (gw v)⁻¹ (idx nPts (gw v) p) :=
          congrArg _ ((idx_gw u hpl).1.trans ((h p hp).trans (idx_gw v hpl).1.symm))
      _ = p := idx_inv_idx _ _
  have := fix_base _ (key 0 (by simp)) (key 2 (by simp)) (key 4 (by simp))
  exact (inv_mul_eq_one.1 this).symm

@[expose] def cv (l : ℕ) : List ℕ := if l < 2 then [0] else if l = 2 then [1] else [1, 1, 1]

@[expose] def cvw (w : List ℕ) : List ℕ := (w.map cv).flatten

theorem gw_one (l : Nat) : gw [l] = gl l := by simp [gw]

theorem gw_three : gw [1, 1, 1] = gb * gb * gb := by
  simp [gw, gl_ne, mul_assoc]

theorem lj1 : FixKit.ONJ.letterJ 1 = ga := inv_eq_of_mul_eq_one_right ga_sq

theorem lj3 : FixKit.ONJ.letterJ 3 = gb * gb * gb := by
  have : gb * (gb * gb * gb) = 1 := by simpa [mul_assoc] using gb_four
  exact inv_eq_of_mul_eq_one_right this

theorem gw_cv {l : Nat} (hl : l < 4) : gw (cv l) = FixKit.ONJ.letterJ l := by
  by_cases h0 : l = 0
  · subst h0
    rw [show cv 0 = [0] from rfl, gw_one, gl_zero]; rfl
  by_cases h1 : l = 1
  · subst h1
    rw [show cv 1 = [0] from rfl, gw_one, gl_zero, lj1]
  by_cases h2 : l = 2
  · subst h2
    rw [show cv 2 = [1] from rfl, gw_one, gl_ne (by norm_num)]; rfl
  · have h3 : l = 3 := by omega
    subst h3
    rw [show cv 3 = [1, 1, 1] from rfl, gw_three, lj3]

theorem gw_cvw (w : List Nat) (hw : ∀ l ∈ w, l < 4) : gw (cvw w) = evalWord w := by
  induction w with
  | nil => simp [cvw, gw, evalWord]
  | cons l w ih =>
    have hl : l < 4 := hw l List.mem_cons_self
    have ih' := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have e : cvw (l :: w) = cv l ++ cvw w := by simp [cvw]
    rw [e, gw_append, ih', gw_cv hl]
    simp [evalWord]

@[expose] def repWdN (n : Nat) : List Nat := if h : n < 30 then repWd ⟨n, h⟩ else []

theorem repWdN_eq (i : Fin 30) : repWdN i.val = repWd i := by
  simp [repWdN, i.isLt]

/-- the base-point test that `x_m * r m * x_m⁻¹ = rep (fuseI m)` -/
@[expose] noncomputable def conjCheck (m : Nat) : Bool :=
  ([0, 2, 4] : List Nat).all fun p =>
    decide (wap (conjW.getD m [] ++ hWord m ++ winv (conjW.getD m [])) p =
      wap (cvw (repWdN (fuseI.getD m 0))) p)

theorem conj_of_check (m : Nat) (i : Fin 30) (hmi : fuseI.getD m 0 = i.val)
    (h : conjCheck m = true) : IsConj (gw (hWord m)) (rep i) := by
  have hall : ∀ p ∈ ([0, 2, 4] : List Nat),
      wap (conjW.getD m [] ++ hWord m ++ winv (conjW.getD m [])) p =
        wap (cvw (repWdN (fuseI.getD m 0))) p := by
    intro p hp
    unfold conjCheck at h
    simpa using (List.all_eq_true.1 h) p hp
  have e := gw_eq_of_base _ _ hall
  rw [hmi, repWdN_eq] at e
  refine isConj_iff.2 ⟨gw (conjW.getD m []), ?_⟩
  have hL : gw (conjW.getD m [] ++ hWord m ++ winv (conjW.getD m [])) =
      gw (conjW.getD m []) * gw (hWord m) * (gw (conjW.getD m []))⁻¹ :=
    (gw_append _ _).trans (congrArg₂ (· * ·) (gw_append _ _) (gw_winv _))
  have hR : gw (cvw (repWd i)) = rep i := (gw_cvw _ (repW_lt i)).trans (rep_eq_word i).symm
  exact hL.symm.trans (e.trans hR)

end CFSG.LeanEval.Ore.ONanD
