module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.TwoHom
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.NegForm
public import LeanEval.Ore.Lie.ExcSmall.RouteP
public import LeanEval.Ore.Lie.ExcResidue.BitStep
public import LeanEval.Ore.Lie.F4.GaussCoord

/-!
# From the group-level bit lemma to the Levi core with even `A₁` component (q = 2)

`pos_levi_form` / `neg_levi_form` are the two coordinate translations (sorried): the `j`-simple
coordinate of `u = q * x_j(b)` (`q ∈ Rad j`) is that of its Levi part, and dually for `NegRad`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.Chev

/-- The field `𝔽₂`. -/
abbrev F2 := ZMod 2
/-- The special linear group `SL_n(𝔽₂)`. -/
abbrev SL (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) F2

/-- `x²+x+1` companion (order 3). -/
@[expose] def c3 : SL 2 := ⟨!![0, 1; 1, 1], by decide⟩

/-- The `A₁`-component lies in `⟨c3⟩ = A₃ ⊂ S₃ = SL₂(2)`. -/
@[expose] def Even2 (A : SL 2) : Prop := A ∈ Subgroup.zpowers c3

/-- Lower and upper unitriangular `2×2` with equal off-diagonal entries multiply into `⟨c3⟩`. -/
theorem even2_of_entries (L U : SL 2) (hL : LowerUni (L : Matrix (Fin 2) (Fin 2) F2))
    (hU : UpperUni (U : Matrix (Fin 2) (Fin 2) F2))
    (h : (L : Matrix (Fin 2) (Fin 2) F2) 1 0 = (U : Matrix (Fin 2) (Fin 2) F2) 0 1) :
    Even2 (L * U) := by
  obtain ⟨hL0, hL1⟩ := hL
  obtain ⟨hU0, hU1⟩ := hU
  obtain ⟨a, ha⟩ : ∃ a : F2, (L : Matrix (Fin 2) (Fin 2) F2) 1 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : F2, (U : Matrix (Fin 2) (Fin 2) F2) 0 1 = b := ⟨_, rfl⟩
  have hab : a = b := by rw [← ha, ← hb, h]
  subst hab
  have hLm : (L : Matrix (Fin 2) (Fin 2) F2) = !![1, 0; a, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hL1, hL0 0 1 (by decide), ha]
  have hUm : (U : Matrix (Fin 2) (Fin 2) F2) = !![1, a; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hU1, hU0 1 0 (by decide), hb]
  have hprod : ((L * U : SL 2) : Matrix (Fin 2) (Fin 2) F2) = !![1, a; a, a * a + 1] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hLm, hUm]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  unfold Even2
  fin_cases a
  · have : L * U = 1 := by
      apply Subtype.ext; rw [hprod]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> rfl
    rw [this]; exact one_mem _
  · have : L * U = c3 ^ 2 := by
      apply Subtype.ext; rw [hprod]
      simp only [c3, Matrix.SpecialLinearGroup.coe_pow]
      decide +kernel
    rw [this]; exact Subgroup.npow_mem_zpowers _ _

section generic

variable {τ : Tag} {m₁ : ℕ} {n₁ : Fin m₁ → Fin τ.rank} {n₂ : Fin 1 → Fin τ.rank}
  {π : SL (m₁ + 1) × SL 2 →* ModGL τ F2}

/-- common hypotheses -/
structure PathData (τ : Tag) {m₁ : ℕ} (n₁ : Fin m₁ → Fin τ.rank) (n₂ : Fin 1 → Fin τ.rank) : Prop where
  p₁ : IsPath τ m₁ n₁
  p₂ : IsPath τ 1 n₂
  o : ∀ a b, τ.cartan (n₁ a) (n₂ b) = 0
  o' : ∀ a b, τ.cartan (n₂ b) (n₁ a) = 0
  r₁ : PathRootsOK τ n₁
  r : PathRoots2OK τ n₁ n₂

theorem pos_levi_form (hD : PathData τ n₁ n₂) (h : TwoHomSpec n₁ n₂ π) {u q : ModGL τ F2}
    {b : F2} (hq : q ∈ Rad τ F2 (n₂ 0)) (hu : u = q * xUnit τ F2 (n₂ 0) b) :
    ∃ ul ∈ parabolicLeviUnipotent τ F2 (pathSet n₁ ∪ pathSet n₂),
      ∃ y ∈ parabolicRadical τ F2 (pathSet n₁ ∪ pathSet n₂), u = ul * y ∧
      ∃ U : SL (m₁ + 1) × SL 2, UpperUni (U.1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) F2) ∧
        UpperUni (U.2 : Matrix (Fin 2) (Fin 2) F2) ∧ π U = ul ∧
        (U.2 : Matrix (Fin 2) (Fin 2) F2) 0 1 = b := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ⟩ := h
  obtain ⟨y, hy, U₁, hU₁, ul, hul, hulU, hu2⟩ :=
    pos_form_gen hD.p₁ hD.p₂ hD.o hD.o' hD.r₁ hD.r h₁ hq hu
  refine ⟨ul, hul, y, hy, hu2, (U₁, Matrix.SpecialLinearGroup.transvection
    (show (0 : Fin 2) ≠ 1 by decide) b), hU₁,
    (transvection_mem_UpSub (show (0 : Fin 2) < 1 by decide) b).1, ?_, ?_⟩
  · rw [hπ, hulU, h₂.2 0 1 (by decide), pathRoot_one_one,
      cast_eq_one_of_sign (h₂.1 0 1), one_mul, pinnedX_single]
  · simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection]

theorem neg_levi_form (hD : PathData τ n₁ n₂) (h : TwoHomSpec n₁ n₂ π) {v n : ModGL τ F2}
    {c : F2} (hn : n ∈ NegRad τ F2 (n₂ 0)) (hv : v = yUnit τ F2 (n₂ 0) c * n) :
    ∃ x ∈ oppRadical τ F2 (pathSet n₁ ∪ pathSet n₂),
      ∃ vl ∈ negLeviUnipotent τ F2 (pathSet n₁ ∪ pathSet n₂), v = x * vl ∧
      ∃ L : SL (m₁ + 1) × SL 2, LowerUni (L.1 : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) F2) ∧
        LowerUni (L.2 : Matrix (Fin 2) (Fin 2) F2) ∧ π L = vl ∧
        (L.2 : Matrix (Fin 2) (Fin 2) F2) 1 0 = c := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ⟩ := h
  obtain ⟨x, hx, L₁, hL₁, vl, hvl, hvlL, hv2⟩ :=
    neg_form_gen hD.p₁ hD.p₂ hD.o hD.o' hD.r₁ hD.r h₁ hn hv
  refine ⟨x, hx, vl, hvl, hv2, (L₁, Matrix.SpecialLinearGroup.transvection
    (show (1 : Fin 2) ≠ 0 by decide) c), hL₁,
    (transvection_mem_LoSub (show (0 : Fin 2) < 1 by decide) c).1, ?_, ?_⟩
  · rw [hπ, hvlL, h₂.2 1 0 (by decide), pathRoot_neg n₂ (by decide : (0 : Fin 2) ≠ 1),
      pathRoot_one_one, cast_eq_one_of_sign (h₂.1 1 0), one_mul, pinnedX_neg_single]
  · simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection]

/-- Group-level bit ⇒ Levi core with even `A₁` component. -/
theorem core_of_group_bit (hD : PathData τ n₁ n₂) (h : TwoHomSpec n₁ n₂ π)
    {w : ModGL τ F2} {c b : F2} {n q : ModGL τ F2} (hn : n ∈ NegRad τ F2 (n₂ 0))
    (hq : q ∈ Rad τ F2 (n₂ 0))
    (e : w = (yUnit τ F2 (n₂ 0) c * n) * (q * xUnit τ F2 (n₂ 0) b)) (hcb : c = b) :
    ∃ x ∈ oppRadical τ F2 (pathSet n₁ ∪ pathSet n₂), ∃ A : SL (m₁ + 1) × SL 2, Even2 A.2 ∧
      ∃ y ∈ parabolicRadical τ F2 (pathSet n₁ ∪ pathSet n₂), w = x * π A * y := by
  obtain ⟨x, hx, vl, -, hv, L, -, hL2, hLv, hLc⟩ := neg_levi_form hD h (c := c) hn rfl
  obtain ⟨ul, -, y, hy, hu, U, -, hU2, hUu, hUb⟩ := pos_levi_form hD h (b := b) hq rfl
  refine ⟨x, hx, L * U, ?_, y, hy, ?_⟩
  · exact even2_of_entries L.2 U.2 hL2 hU2 (by rw [hLc, hUb, hcb])
  · rw [e, hv, hu, map_mul, hLv, hUu]
    group

end generic

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
