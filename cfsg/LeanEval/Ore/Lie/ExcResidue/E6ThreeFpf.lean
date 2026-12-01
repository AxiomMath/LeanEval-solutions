module

public import LeanEval.Ore.Lie.ExcResidue.E6ThreeBridge
public import LeanEval.Ore.Lie.ExcResidue.WeylFlipOdd
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E6Tab.GlueA
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E6Tab.Src_a_c

/-!
# E6(3): fixed-point-freeness of `c = τ₁ · π(S₀)` on the radicals (WP3 layer certificates)

`S₀ = lw lS0` is written in adjacent transvection letters; `τ₁ = α₂^∨(-1)` as the ten x/y-letters
`(x(-1) y(1) x(-1))²` of node `α₂` with `x(-1) = x(1)²`.  For a normalised `π` (`hx`, `hy`),
`c = cUnit E6 3 (tauWord ++ wordS0)`, and the layers `±1, ±2` are certified in `RootModel/E6Tab`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.E6Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue CFSG.LeanEval.Ore.ExcResidue.RM CFSG.LeanEval.Ore.ExcResidue.RM.E6Tab

/-- `S₀` as a word in adjacent letters (`(i, true) = t_{i,i+1}(1)`, `(i, false) = t_{i+1,i}(1)`). -/
@[expose] def lS0 : List (Fin 5 × Bool) :=
  [(1, true), (1, true), (1, false), (2, true), (2, false), (2, false), (3, true), (3, false), (3, false),
   (4, true), (4, false), (4, false), (2, true), (3, true), (4, true), (3, true), (3, true), (4, true),
   (4, true), (2, true), (2, true), (3, true), (4, true), (3, true), (3, true), (4, true), (4, true),
   (3, true), (4, true), (3, true), (3, true), (4, true), (4, true), (3, true), (4, true), (3, true),
   (3, true), (4, true), (4, true), (4, true)]

/-- the torus letters of `τ₁ = torusElt α₂ (-1)` -/
@[expose] def tauWord : List (Bool × ℕ) :=
  [(true, 1), (true, 1), (false, 1), (true, 1), (true, 1), (true, 1), (true, 1), (false, 1), (true, 1), (true, 1)]

@[expose] def wordS0 : List (Bool × ℕ) := lS0.map fun p => (p.2, (nodeE6 p.1 : ℕ))

theorem word_c_eq : tauWord ++ wordS0 = word_c := by decide +kernel

theorem cUnit_append' (w w' : List (Bool × ℕ)) :
    cUnit Tag.E6 3 (w ++ w') = cUnit Tag.E6 3 w * cUnit Tag.E6 3 w' := by
  simp [cUnit, List.map_append, List.prod_append]

theorem weylElt_neg_one_E6 : weylElt Tag.E6 (ZMod 3) ⟨1, by decide⟩ (-1) =
    xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 1 * xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 1 *
      yUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 1 *
      (xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 1 * xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 1) := by
  have hx : xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 2 =
      xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 1 * xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 1 := by
    rw [← xUnit_add]; congr 1
  rw [CFSG.Blueprint.Chevalley.weylElt_eq_xUnit_mul]
  have key : ∀ a b c : ZMod 3, a = 2 → b = 1 → c = 2 →
      xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ a * yUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ b *
        xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ c =
      xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 2 * yUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 1 *
        xUnit Tag.E6 (ZMod 3) ⟨1, by decide⟩ 2 := by
    rintro _ _ _ rfl rfl rfl; rfl
  rw [key _ _ _ (by decide) (by decide) (by decide), hx]

theorem tau1E6_eq_cUnit : tau1E6 = cUnit Tag.E6 3 tauWord := by
  have h1 : Tag.E6.idx 1 = (⟨1, by decide⟩ : Fin Tag.E6.rank) := idx_val (τ := Tag.E6) ⟨1, by decide⟩
  have ht : tau1E6 = torusElt Tag.E6 (ZMod 3) ⟨1, by decide⟩ (-1) :=
    (torusElt_eq_rootDiagUnit _ _).symm
  rw [ht]
  unfold torusElt
  rw [weylElt_neg_one_E6]
  simp only [cUnit, tauWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h1,
    mul_assoc]

theorem fpf_c_lw
    {π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3)}
    (hx : ∀ i : Fin 5, π (tU (ZMod 3) 5 i) = xUnit Tag.E6 (ZMod 3) (nodeE6 i) 1)
    (hy : ∀ i : Fin 5, π (tD (ZMod 3) 5 i) = yUnit Tag.E6 (ZMod 3) (nodeE6 i) 1) :
    (∀ y ∈ parabolicRadical Tag.E6 (ZMod 3) (pathSet nodeE6),
      (tau1E6 * π (lw (ZMod 3) 5 lS0)) * y = y * (tau1E6 * π (lw (ZMod 3) 5 lS0)) → y = 1) ∧
    (∀ y ∈ oppRadical Tag.E6 (ZMod 3) (pathSet nodeE6),
      (tau1E6 * π (lw (ZMod 3) 5 lS0)) * y = y * (tau1E6 * π (lw (ZMod 3) 5 lS0)) → y = 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hlist : ∀ l : List (Fin 5 × Bool), π (lw (ZMod 3) 5 l) =
      cUnit Tag.E6 3 (l.map fun p => (p.2, (nodeE6 p.1 : ℕ))) ∧
      π (lw (ZMod 3) 5 l) ∈ parabolicLevi Tag.E6 (ZMod 3) (pathSet nodeE6) := by
    intro l
    induction l with
    | nil => exact ⟨by simp [lw, cUnit], by simp [lw]⟩
    | cons p l ih =>
      obtain ⟨i, b⟩ := p
      have hj : nodeE6 i ∈ pathSet nodeE6 := ⟨i, rfl⟩
      have hidx : Tag.E6.idx (nodeE6 i : ℕ) = nodeE6 i := idx_val _ _
      cases b
      · have h1 : π (lw (ZMod 3) 5 ((i, false) :: l)) = yUnit Tag.E6 (ZMod 3) (nodeE6 i) 1 *
            π (lw (ZMod 3) 5 l) := by
          rw [← hy i, ← map_mul]; simp [lw]
        refine ⟨?_, ?_⟩
        · rw [h1, ih.1]; simp [cUnit, hidx]
        · rw [h1]; exact Subgroup.mul_mem _ (yUnit_mem_parabolicLevi hj 1) ih.2
      · have h1 : π (lw (ZMod 3) 5 ((i, true) :: l)) = xUnit Tag.E6 (ZMod 3) (nodeE6 i) 1 *
            π (lw (ZMod 3) 5 l) := by
          rw [← hx i, ← map_mul]; simp [lw]
        refine ⟨?_, ?_⟩
        · rw [h1, ih.1]; simp [cUnit, hidx]
        · rw [h1]; exact Subgroup.mul_mem _ (xUnit_mem_parabolicLevi hj 1) ih.2
  obtain ⟨hceq, hsL⟩ := hlist lS0
  have htL : tau1E6 ∈ parabolicLevi Tag.E6 (ZMod 3) (pathSet nodeE6) :=
    torusGroup_le_parabolicLevi _ (by
      have : tau1E6 = torusElt Tag.E6 (ZMod 3) ⟨1, by decide⟩ (-1) :=
        (torusElt_eq_rootDiagUnit _ _).symm
      rw [this]; exact torusElt_mem_torusGroup _ _)
  have hcw : tau1E6 * π (lw (ZMod 3) 5 lS0) = cUnit Tag.E6 3 word_c := by
    rw [hceq, tau1E6_eq_cUnit, ← word_c_eq, cUnit_append']; rfl
  exact fpf_of_hgr_a hcw (mul_mem htL hsL) hgr_a_c

end CFSG.LeanEval.Ore.ExcResidue.E6Three
