module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.Pending
public import LeanEval.Ore.Lie.ExcResidue.F4Three.LeviHom
public import LeanEval.Ore.Lie.ExcResidue.RootModel.Cert
public import LeanEval.Ore.Lie.ExcResidue.RootModel.F4Tab.GlueA

/-!
# F4(3): sources as letter words, and the bridge `π c = cUnit word`

A *word source* is `(w1, w2, e)` with `w1` a word in the adjacent transvections of `SL₃(3)`,
`w2` a word in the two transvections of `SL₂(3)`, and `e` the flag for the factor `z = diag(1,-1)`.
Its element of `L = SL₃(3) × GL₂(3)` is `(lw3 w1, lw2 w2 * (if e then Dgl else 1))`.  For a *normalized*
Levi hom (`π` sends the adjacent transvections with coefficient `1` to `x(1)`, `y(1)` of the nodes),
`π c = cUnit F4 3 (wordOf s)`; the certificates of `RootModel/F4Tab` are about `cUnit`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue.RM CFSG.LeanEval.Ore.ExcResidue.RM.F4TabOld

/-- `t_{i,i+1}(1)` in `SL₃(3)`, resp. `t_{i+1,i}(1)` (`true` = upper). -/
@[expose] def tl3 (i : Fin 2) (b : Bool) : Matrix.SpecialLinearGroup (Fin 3) F3 :=
  if b then Matrix.SpecialLinearGroup.transvection (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) 1
  else Matrix.SpecialLinearGroup.transvection (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') 1

/-- `t_{01}(1)` resp. `t_{10}(1)` in `SL₂(3)`. -/
@[expose] def tl2 (b : Bool) : Matrix.SpecialLinearGroup (Fin 2) F3 :=
  if b then Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) 1
  else Matrix.SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) 1

@[expose] def lw3 (l : List (Fin 2 × Bool)) : Matrix.SpecialLinearGroup (Fin 3) F3 :=
  (l.map fun p => tl3 p.1 p.2).prod

@[expose] def lw2 (l : List Bool) : Matrix.SpecialLinearGroup (Fin 2) F3 := (l.map tl2).prod

/-- A word source. -/
structure SrcW where
  w1 : List (Fin 2 × Bool)
  w2 : List Bool
  e : Bool

/-- Its element of `L`. -/
@[expose] def SrcW.elt (s : SrcW) : LGrp :=
  (lw3 s.w1, Matrix.SpecialLinearGroup.toGL (lw2 s.w2) * (if s.e then Dgl else 1))

/-- `z = h_{α3}(-1)` as letters: `(x(-1) y(1) x(-1))²` with `x(-1) = x(1)²`. -/
@[expose] def zWord : List (Bool × ℕ) :=
  [(true, 2), (true, 2), (false, 2), (true, 2), (true, 2), (true, 2), (true, 2), (false, 2), (true, 2), (true, 2)]

/-- The letters of a word source (as `F4` node letters; `A₂` nodes `0,1`, `A₁` node `3`). -/
@[expose] def SrcW.word (s : SrcW) : List (Bool × ℕ) :=
  s.w1.map (fun p => (p.2, p.1.val)) ++ s.w2.map (fun b => (b, 3)) ++ (if s.e then zWord else [])

theorem cUnit_zWord : cUnit Tag.F4 3 zWord = torusElt Tag.F4 (ZMod 3) 2 (-1) := by
  have hx : xUnit Tag.F4 (ZMod 3) 2 (-1) = xUnit Tag.F4 (ZMod 3) 2 1 * xUnit Tag.F4 (ZMod 3) 2 1 := by
    rw [← xUnit_add]; congr 1
  have h2 : Tag.F4.idx 2 = (2 : Fin Tag.F4.rank) := idx_val (τ := Tag.F4) 2
  have e0 : (((-1 : (ZMod 3)ˣ)) : ZMod 3) = -1 := by decide
  have e1 : ((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3) = -1 := by decide
  have e2 : (- -1 : ZMod 3) = 1 := by decide
  simp only [cUnit, zWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h2]
  unfold torusElt
  simp only [CFSG.Blueprint.Chevalley.weylElt_eq_xUnit_mul, e1, e2, e0, hx, mul_assoc]

theorem cUnit_append (w w' : List (Bool × ℕ)) : cUnit Tag.F4 3 (w ++ w') = cUnit Tag.F4 3 w * cUnit Tag.F4 3 w' := by
  simp [cUnit, List.map_append, List.prod_append]

theorem idx_A2 (i : Fin 2) : Tag.F4.idx i.val = nodeF4A2 i := by
  revert i; decide

theorem idx_A1 : Tag.F4.idx 3 = nodeF4A1 0 := by decide

section
variable {π : LGrp →* ModGL Tag.F4 F3}
  (hx1 : ∀ i : Fin 2, π (tl3 i true, 1) = xUnit Tag.F4 F3 (nodeF4A2 i) 1)
  (hy1 : ∀ i : Fin 2, π (tl3 i false, 1) = yUnit Tag.F4 F3 (nodeF4A2 i) 1)
  (hx2 : π (1, Matrix.SpecialLinearGroup.toGL (tl2 true)) = xUnit Tag.F4 F3 (nodeF4A1 0) 1)
  (hy2 : π (1, Matrix.SpecialLinearGroup.toGL (tl2 false)) = yUnit Tag.F4 F3 (nodeF4A1 0) 1)
  (hz : π zL = torusElt Tag.F4 F3 2 (-1))

include hx1 hy1 in
theorem pi_lw3 (l : List (Fin 2 × Bool)) :
    π (lw3 l, 1) = cUnit Tag.F4 3 (l.map (fun p => (p.2, p.1.val))) := by
  induction l with
  | nil =>
    have h1 : ((1 : Matrix.SpecialLinearGroup (Fin 3) F3), (1 : GL (Fin 2) F3)) = (1 : LGrp) := rfl
    simp [lw3, cUnit, h1]
  | cons a l ih =>
    have e : (lw3 (a :: l), (1 : GL (Fin 2) F3)) = (tl3 a.1 a.2, 1) * (lw3 l, 1) := by
      simp [lw3]
    rw [e, map_mul, ih]
    obtain ⟨i, b⟩ := a
    cases b
    · simp only [List.map_cons, cUnit, List.prod_cons] at *
      rw [hy1 i, idx_A2]
    · simp only [List.map_cons, cUnit, List.prod_cons] at *
      rw [hx1 i, idx_A2]

include hx2 hy2 in
theorem pi_lw2 (l : List Bool) :
    π (1, Matrix.SpecialLinearGroup.toGL (lw2 l)) = cUnit Tag.F4 3 (l.map (fun b => (b, 3))) := by
  induction l with
  | nil =>
    have h1 : ((1 : Matrix.SpecialLinearGroup (Fin 3) F3), (1 : GL (Fin 2) F3)) = (1 : LGrp) := rfl
    simp [lw2, cUnit, h1]
  | cons b l ih =>
    have e : ((1 : Matrix.SpecialLinearGroup (Fin 3) F3), Matrix.SpecialLinearGroup.toGL (lw2 (b :: l))) =
        (1, Matrix.SpecialLinearGroup.toGL (tl2 b)) * (1, Matrix.SpecialLinearGroup.toGL (lw2 l)) := by
      simp [lw2]
    rw [e, map_mul, ih]
    cases b
    · simp only [List.map_cons, cUnit, List.prod_cons] at *
      rw [hy2, idx_A1]
    · simp only [List.map_cons, cUnit, List.prod_cons] at *
      rw [hx2, idx_A1]

include hx1 hy1 hx2 hy2 hz in
theorem pi_elt (s : SrcW) : π s.elt = cUnit Tag.F4 3 s.word := by
  have e : s.elt = (lw3 s.w1, 1) * (1, Matrix.SpecialLinearGroup.toGL (lw2 s.w2)) *
      (1, (if s.e then Dgl else 1)) := by
    simp [SrcW.elt]
  rw [e, map_mul, map_mul, pi_lw3 hx1 hy1, pi_lw2 hx2 hy2, SrcW.word, cUnit_append, cUnit_append]
  congr 1
  cases h : s.e
  · have h1 : ((1 : Matrix.SpecialLinearGroup (Fin 3) F3), (1 : GL (Fin 2) F3)) = (1 : LGrp) := rfl
    simp [cUnit, h1]
  · have : ((1 : Matrix.SpecialLinearGroup (Fin 3) F3), (Dgl : GL (Fin 2) F3)) = zL := Prod.ext rfl (Units.ext rfl)
    simp only [if_true, this, hz, cUnit_zWord]
end

/-- Group-level fpf for a word source, from the layer certificate `Hgr_a`. -/
theorem fpf_srcW {π : LGrp →* ModGL Tag.F4 F3}
    (hx1 : ∀ i : Fin 2, π (tl3 i true, 1) = xUnit Tag.F4 F3 (nodeF4A2 i) 1)
    (hy1 : ∀ i : Fin 2, π (tl3 i false, 1) = yUnit Tag.F4 F3 (nodeF4A2 i) 1)
    (hx2 : π (1, Matrix.SpecialLinearGroup.toGL (tl2 true)) = xUnit Tag.F4 F3 (nodeF4A1 0) 1)
    (hy2 : π (1, Matrix.SpecialLinearGroup.toGL (tl2 false)) = yUnit Tag.F4 F3 (nodeF4A1 0) 1)
    (hz : π zL = torusElt Tag.F4 F3 2 (-1))
    (hL : ∀ c, π c ∈ parabolicLevi Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1))
    (s : SrcW) (h : Hgr_a s.word) :
    (∀ y ∈ parabolicRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
      π s.elt * y = y * π s.elt → y = 1) ∧
    (∀ y ∈ oppRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
      π s.elt * y = y * π s.elt → y = 1) :=
  fpf_of_hgr_a (pi_elt hx1 hy1 hx2 hy2 hz s) (hL s.elt) h

/-- Same, with the normalisation packaged as `NormG1` (as produced by `exists_leviHom_F4a`). -/
theorem fpf_srcW_norm {π : LGrp →* ModGL Tag.F4 F3} (hN : NormG1 (π.comp incG1))
    (hz : π zL = torusElt Tag.F4 F3 2 (-1))
    (hL : ∀ c, π c ∈ parabolicLevi Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1))
    (s : SrcW) (h : Hgr_a s.word) :
    (∀ y ∈ parabolicRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
      π s.elt * y = y * π s.elt → y = 1) ∧
    (∀ y ∈ oppRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
      π s.elt * y = y * π s.elt → y = 1) := by
  refine fpf_srcW ?_ ?_ ?_ ?_ hz hL s h
  · intro i; simpa [tl3, incG1] using hN.1 i 1
  · intro i; simpa [tl3, incG1] using hN.2.1 i 1
  · simpa [tl2, incG1] using hN.2.2.1 0 1
  · simpa [tl2, incG1] using hN.2.2.2 0 1

/-- `c⁻¹` is fpf wherever `c` is. -/
theorem fpf_inv_of {G : Type*} [Group G] {R : Set G} {c : G}
    (h : ∀ y ∈ R, c * y = y * c → y = 1) : ∀ y ∈ R, c⁻¹ * y = y * c⁻¹ → y = 1 := by
  intro y hy hc
  apply h y hy
  calc c * y = c * (y * c⁻¹) * c := by group
    _ = c * (c⁻¹ * y) * c := by rw [← hc]
    _ = y * c := by group

end CFSG.LeanEval.Ore.ExcResidue.F4Three
