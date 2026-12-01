module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Defs

set_option maxSynthPendingDepth 3

/-!
# Scaling `fam3` intersection numbers (Leaf 3 of `bertini_base_curve`)

Replacing the first `d - 1` slots `L ≅ H^m` of `fam3 L P Q (d+1)` by `H`, one at a time, each
step divides by `m` (`inum_slot`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

theorem inum_fam3_scale_proof (d : ℕ) (hd2 : 2 ≤ d)
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) (H L : Inv X) (m : ℕ)
    (hL : Nonempty (L.1 ≅ tensorPower X.presheaf X.ringCatSheaf.2 H.1 (m : ℤ))) (P Q : Inv X) :
    inum f (d + 1) hdX.le (fam3 L P Q (d + 1)) =
      (m : ℤ) ^ (d - 1) * inum f (d + 1) hdX.le (fam3 H P Q (d + 1)) := by
  let G : ℕ → Fin (d + 1) → Inv X := fun r j =>
    if j.val < r then H else if j.val + 2 < d + 1 then L else if j.val + 2 = d + 1 then P else Q
  have key : ∀ r, r ≤ d - 1 →
      inum f (d + 1) hdX.le (G 0) = (m : ℤ) ^ r * inum f (d + 1) hdX.le (G r) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hrd : r < d + 1 := by omega
      have hG : G r = Function.update (G (r + 1)) ⟨r, hrd⟩ L := by
        funext j
        by_cases hj : j = ⟨r, hrd⟩
        · subst hj
          rw [Function.update_self]
          simp only [G]
          rw [if_neg (by omega), if_pos (by simp; omega)]
        · rw [Function.update_of_ne hj]
          have hjr : j.val ≠ r := fun h => hj (Fin.ext h)
          simp only [G]
          by_cases h1 : j.val < r
          · simp [h1, show j.val < r + 1 by omega]
          · simp [h1, show ¬ j.val < r + 1 by omega]
      have hA : G (r + 1) ⟨r, hrd⟩ = H := by simp [G]
      have := inum_slot f hdX.le (G (r + 1)) ⟨r, hrd⟩ H L m hA hL
      rw [← hG] at this
      rw [ih (by omega), this, pow_succ]
      ring
  have h := key (d - 1) le_rfl
  have e0 : G 0 = fam3 L P Q (d + 1) := by funext j; simp [G, fam3]
  have ed : G (d - 1) = fam3 H P Q (d + 1) := by
    funext j; simp only [G, fam3]
    by_cases h1 : j.val < d - 1
    · rw [if_pos h1, if_pos (by omega)]
    · have h2 : ¬ (j.val + 2 < d + 1) := by omega
      rw [if_neg h1, if_neg h2, if_neg h2]
  rw [← e0, h, ed]

end KLOS.P648.Hodge

end
