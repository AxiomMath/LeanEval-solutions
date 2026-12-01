module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue

set_option maxSynthPendingDepth 3

/-!
# Step A (book 6.4.7): bookkeeping for `div g + d E`

A divisor `div g + d E` (`g ≠ 0`, `d ≥ 1`, `E` `ℚ`-Cartier, `E ~ m H`) is `ℚ`-Cartier and linearly
similar to `H`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647.Leaf
open KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem isCartierAt_nsmul' {D : Div X} {x : X} (h : IsCartierAt D x) (d : ℕ) :
    IsCartierAt (d • D) x := by
  induction d with
  | zero => exact ⟨1, one_ne_zero, fun y _ => by simp [ord_one]⟩
  | succ n ih =>
    obtain ⟨g, hg0, hg⟩ := h
    obtain ⟨g', hg0', hg'⟩ := ih
    refine ⟨g' * g, mul_ne_zero hg0' hg0, fun y hy => ?_⟩
    rw [Scheme.ord_mul hg0' hg0, hg' y hy, hg y hy, succ_nsmul]
    rfl

theorem isCartierAt_add' {D D' : Div X} {x : X} (h : IsCartierAt D x) (h' : IsCartierAt D' x) :
    IsCartierAt (D + D') x := by
  obtain ⟨g, hg0, hg⟩ := h
  obtain ⟨g', hg0', hg'⟩ := h'
  refine ⟨g * g', mul_ne_zero hg0 hg0', fun y hy => ?_⟩
  rw [Scheme.ord_mul hg0 hg0', hg y hy, hg' y hy]
  rfl

theorem isQCartier_add' {D D' : Div X} (h : IsQCartier D) (h' : IsQCartier D') :
    IsQCartier (D + D') := by
  obtain ⟨m, hm, hmD⟩ := h
  obtain ⟨m', hm', hmD'⟩ := h'
  refine ⟨m * m', Nat.mul_pos hm hm', fun x => ?_⟩
  have h1 := isCartierAt_nsmul' (hmD x) m'
  have h2 := isCartierAt_nsmul' (hmD' x) m
  have h3 := isCartierAt_add' h1 h2
  rw [smul_comm] at h3
  rw [smul_add, mul_smul, mul_smul]
  exact h3

theorem isQCartier_nsmul' {D : Div X} (h : IsQCartier D) {d : ℕ} (hd : 0 < d) :
    IsQCartier (d • D) := by
  obtain ⟨m, hm, hmD⟩ := h
  refine ⟨m, hm, fun x => ?_⟩
  have := isCartierAt_nsmul' (hmD x) d
  rwa [smul_comm] at this

theorem isQCartier_divisorOf {g : X.functionField} (hg : g ≠ 0) : IsQCartier (divisorOf g) :=
  ⟨1, one_pos, fun _ => ⟨g, hg, fun y _ => by simp [divisorOf]⟩⟩

theorem fibre_bookkeeping {H E : Div X} {m : ℕ} (hm : 1 ≤ m) (hE : LinEquiv X E (m • H))
    (hEq : IsQCartier E) {g : X.functionField} (hg : g ≠ 0) {d : ℕ} (hd : 0 < d) :
    IsQCartier (divisorOf g + d • E) ∧ LinSimilar (divisorOf g + d • E) H := by
  refine ⟨isQCartier_add' (isQCartier_divisorOf hg) (isQCartier_nsmul' hEq hd), 1, (d * m : ℕ),
    one_ne_zero, by exact_mod_cast (Nat.mul_pos hd hm).ne', ?_⟩
  have h1 : LinEquiv X (divisorOf g + d • E) (d • E) := by
    have : LinEquiv X (divisorOf g) 0 := by
      unfold LinEquiv; rw [sub_zero]; exact ⟨g, hg, fun _ => rfl⟩
    simpa using this.add (LinEquiv.refl (d • E))
  have h2 : LinEquiv X (d • E) (((d * m : ℕ) : ℤ) • H) := by
    have := LinEquiv.nsmul d hE
    rwa [← mul_smul, ← natCast_zsmul] at this
  rw [one_smul]
  exact h1.trans h2

end KLOS.HP647.Leaf

end
