module

public import LeanEval.Ore.Sporadic.LyR3.Five.RhoData

/-!
# Ly 5A: finite facts about `ρ(C(x))` (order 720): no element of order `5` commutes with an element of order `3`
-/

public section

namespace CFSG.LeanEval.Ore.LyR3.Rho

open Matrix

@[expose] def rId : List ℕ := [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]

@[expose] def lpow (l : List ℕ) : ℕ → List ℕ
  | 0 => rId
  | n + 1 => lmul (lpow l n) l

@[expose] def canon (l : List ℕ) : Prop := l.length = 16 ∧ ∀ e ∈ l, e < 5

theorem mxl_rId : mxl rId = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mxl, rId]

theorem mxl_lpow (l : List ℕ) (n : ℕ) : mxl (lpow l n) = mxl l ^ n := by
  induction n with
  | zero => simp [lpow, mxl_rId]
  | succ n ih => simp [lpow, mxl_lmul, ih, pow_succ]

theorem canon_lmul (a b : List ℕ) : canon (lmul a b) := by
  refine ⟨by simp [lmul], ?_⟩
  intro e he
  simp only [lmul, List.mem_map] at he
  obtain ⟨t, -, rfl⟩ := he
  exact Nat.mod_lt _ (by decide)

theorem canon_rId : canon rId := by
  refine ⟨by simp [rId], ?_⟩
  intro e he
  simp [rId] at he
  omega

theorem canon_lpow (l : List ℕ) (n : ℕ) : canon (lpow l n) := by
  cases n with
  | zero => exact canon_rId
  | succ n => exact canon_lmul _ _

theorem mxl_inj {a b : List ℕ} (ha : canon a) (hb : canon b) (h : mxl a = mxl b) : a = b := by
  apply List.ext_getElem (ha.1.trans hb.1.symm)
  intro t h1 h2
  have h16 : t < 16 := ha.1 ▸ h1
  have key : ∀ i j : Fin 4, ((a.getD (4 * i.val + j.val) 0 : ℕ) : ZMod 5) =
      ((b.getD (4 * i.val + j.val) 0 : ℕ) : ZMod 5) := fun i j => congrFun (congrFun h i) j
  have ht : ∃ i j : Fin 4, 4 * i.val + j.val = t :=
    ⟨⟨t / 4, by omega⟩, ⟨t % 4, by omega⟩, by simp; omega⟩
  obtain ⟨i, j, hij⟩ := ht
  have := key i j
  rw [hij] at this
  have hga : a.getD t 0 = a[t] := by simp [List.getD_eq_getElem?_getD, h1]
  have hgb : b.getD t 0 = b[t] := by simp [List.getD_eq_getElem?_getD, h2]
  rw [hga, hgb] at this
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ 5).1 this
  have la : a[t] < 5 := ha.2 _ (List.getElem_mem h1)
  have lb : b[t] < 5 := hb.2 _ (List.getElem_mem h2)
  rw [Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb] at h3
  exact h3

theorem canon_rEl : (List.range 720).all (fun k => (rEl k).length == 16 && (rEl k).all (· < 5)) = true := by
  decide +kernel

@[expose] def l3 (l : List ℕ) : List ℕ := lmul (lmul l l) l

@[expose] def l5 (l : List ℕ) : List ℕ := lmul (lmul (lmul l l) (lmul l l)) l

theorem mxl_l3 (l : List ℕ) : mxl (l3 l) = mxl l ^ 3 := by
  simp [l3, mxl_lmul, pow_succ, mul_assoc]

theorem mxl_l5 (l : List ℕ) : mxl (l5 l) = mxl l ^ 5 := by
  simp [l5, mxl_lmul, pow_succ, mul_assoc]

theorem canon_l3 (l : List ℕ) : canon (l3 l) := canon_lmul _ _

theorem canon_l5 (l : List ℕ) : canon (l5 l) := canon_lmul _ _

/-- no element of order divisible by `125` -/
theorem expChk : (List.range 720).all
    (fun k => !(l5 (l5 (l5 (rEl k))) == rId) || l5 (rEl k) == rId) = true := by
  decide +kernel

/-- no element of order `15` or `75` -/
theorem ordChk : (List.range 720).all
    (fun k => !(l3 (l5 (l5 (rEl k))) == rId) || l5 (l5 (rEl k)) == rId || l3 (rEl k) == rId) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.LyR3.Rho
