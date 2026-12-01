module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.Finiteness

set_option maxSynthPendingDepth 3

/-!
# Descent: weak Mordell–Weil + a height function give finite generation

Pure group theory (Hindry–Silverman, *Diophantine Geometry*, Thm C.0.? / Lang, *Fundamentals*,
Ch. 3 Prop. 3.1).  Node `M-desc` of `blueprint/B-mordellWeil.md`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil

/-- **Descent theorem.** Let `G` be an abelian group with `G/2G` finite and a function
`h : G → ℝ` with `h ≥ 0`, finite sublevel sets (Northcott), `h(x + y) ≤ 2 h(x) + C_y`
(for each `y`) and `4 h(x) ≤ h(2x) + C`. Then `G` is finitely generated. -/
theorem fg_of_height_descent {G : Type*} [AddCommGroup G] (h : G → ℝ)
    (h0 : ∀ x, 0 ≤ h x) (hN : ∀ B : ℝ, {x | h x ≤ B}.Finite)
    (hb : ∀ y, ∃ C : ℝ, ∀ x, h (x + y) ≤ 2 * h x + C)
    (hd : ∃ C : ℝ, ∀ x, 4 * h x ≤ h (2 • x) + C)
    (hw : Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range)) :
    AddGroup.FG G := by
  classical
  obtain ⟨c, hc⟩ := hd
  -- representatives of `G / 2G`
  set H := (nsmulAddMonoidHom (α := G) 2).range with hH
  let rep : G ⧸ H → G := fun q => q.out
  have hS : (Set.range rep).Finite := Set.finite_range _
  have hrep : ∀ x : G, ∃ s ∈ Set.range rep, ∃ y : G, x = s + 2 • y := by
    intro x
    refine ⟨rep (QuotientAddGroup.mk x), ⟨_, rfl⟩, ?_⟩
    have h1 : (QuotientAddGroup.mk (rep (QuotientAddGroup.mk x)) : G ⧸ H) =
        QuotientAddGroup.mk x := QuotientAddGroup.out_eq' _
    rw [QuotientAddGroup.eq] at h1
    obtain ⟨y, hy⟩ := h1
    refine ⟨y, ?_⟩
    have : 2 • y = -rep (QuotientAddGroup.mk x) + x := hy
    rw [this]; abel
  -- a uniform constant for `h (x - s)`, `s` a representative
  have hbs : ∃ C : ℝ, ∀ s ∈ Set.range rep, ∀ x, h (x + -s) ≤ 2 * h x + C := by
    choose C hC using fun s : G => hb (-s)
    obtain ⟨M, hM⟩ := (hS.image C).bddAbove
    exact ⟨M, fun s hs x => (hC s x).trans (by
      have := hM ⟨s, hs, rfl⟩
      linarith)⟩
  obtain ⟨C0, hC0⟩ := hbs
  set K : ℝ := (C0 + c) / 4 with hK
  set B : ℝ := 2 * K + 1 with hB
  have hstep : ∀ x : G, B < h x → ∃ s ∈ Set.range rep, ∃ y : G, x = s + 2 • y ∧
      h y ≤ h x / 2 + K := by
    intro x _
    obtain ⟨s, hs, y, hxy⟩ := hrep x
    refine ⟨s, hs, y, hxy, ?_⟩
    have h1 := hc y
    have h2 := hC0 s hs x
    have h3 : x + -s = 2 • y := by rw [hxy]; abel
    rw [h3] at h2
    rw [hK]
    linarith
  set T : Set G := Set.range rep ∪ {x | h x ≤ B} with hT
  have hTfin : T.Finite := hS.union (hN B)
  have key : ∀ m : ℕ, ∀ x : G, h x ≤ B + m → x ∈ AddSubgroup.closure T := by
    intro m
    induction m with
    | zero =>
      intro x hx
      exact AddSubgroup.subset_closure (Or.inr (by simpa using hx))
    | succ m ih =>
      intro x hx
      by_cases hxB : h x ≤ B
      · exact AddSubgroup.subset_closure (Or.inr hxB)
      · push Not at hxB
        obtain ⟨s, hs, y, hxy, hy⟩ := hstep x hxB
        have hy' : h y ≤ B + m := by
          push_cast at hx
          have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have : h y ≤ (B + (m + 1)) / 2 + K := by linarith
          rw [hB] at this ⊢
          linarith
        rw [hxy]
        exact add_mem (AddSubgroup.subset_closure (Or.inl hs))
          (nsmul_mem (ih y hy') 2)
  rw [AddGroup.fg_iff]
  refine ⟨T, ?_, hTfin⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨m, hm⟩ := exists_nat_ge (h x - B)
  exact key m x (by linarith)

end KLOS.MordellWeil

end
