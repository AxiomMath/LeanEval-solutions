module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Chain

set_option maxSynthPendingDepth 3

/-!
# `bertini_base_curve` from the leaves
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

theorem bertini_base_curve_aux (d : ℕ) (hd2 : 2 ≤ d)
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) (hX : NPVar X k f)
    (H : Inv X) (hH : Scheme.Modules.IsAmple X H.1) (z : X) (hz : height z = 1) :
    ∃ (m : ℕ) (L : Inv X) (_ : Nonempty (L.1 ≅ tensorPower X.presheaf X.ringCatSheaf.2 H.1 (m : ℤ)))
      (s : Fin (d - 1) → Γ(L.1, ⊤)) (y : X) (N : ℤ),
      1 ≤ m ∧ closure {z} ⊆ Tj s (d - 1) ∧ height y = 2 ∧
      Tj s (d - 1) ⊆ closure {y} ∧ KAlgClosedAt f y ∧ 0 < N ∧
      ∀ P Q : Inv X, cutNum f P.1 Q.1 y 1 = N * inum f (d + 1) hdX.le (fam3 H P Q (d + 1)) := by
  haveI : CharZero k := hX.charZero
  obtain ⟨m, L, hL, s, w, hm, hzs, hc, hGI⟩ := bertini_base_chain f d hd2 hdX hX H hH z hz
  refine ⟨m, L, hL, s, w (d - 1), (m : ℤ) ^ (d - 1), hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Tj, Set.mem_iInter]
    exact fun i _ => hzs i hx
  · have := hc.height_eq (d - 1) le_rfl
    rw [this, show d + 1 - (d - 1) = 2 by omega]; rfl
  · rw [← hc.closure_eq (d - 1) le_rfl]
  · exact kAlgClosedAt_of_GI f _ hGI
  · exact pow_pos (by exact_mod_cast hm) _
  · intro P Q
    rw [chain_formula f d hd2 hdX L s w hc P Q, inum_fam3_scale f d hd2 hdX H L m hL P Q]

end KLOS.P648.Hodge

end
