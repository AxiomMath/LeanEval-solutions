module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.PolyFn

set_option maxSynthPendingDepth 3

/-!
# Intersections of zero loci of tuples of sections (helper for `Bertini/Tuple`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow

universe u

namespace KLOS.Bertini.Tuple

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The ideal sheaf of the scheme-theoretic intersection `Z(s₁) ∩ ⋯ ∩ Z(s_c)`. -/
def tupleIdeal (L : X.Modules) {c : ℕ} (s : Fin c → Γ(L, ⊤)) : X.IdealSheafData :=
  Finset.univ.sup fun i => zeroSchemeOfSection X L (s i)

theorem tupleIdeal_zero (L : X.Modules) (s : Fin 0 → Γ(L, ⊤)) : tupleIdeal L s = ⊥ := by
  simp [tupleIdeal]

theorem tupleIdeal_cons (L : X.Modules) {c : ℕ} (y : Γ(L, ⊤)) (t : Fin c → Γ(L, ⊤)) :
    tupleIdeal L (Fin.cons y t : Fin (c + 1) → Γ(L, ⊤)) =
      tupleIdeal L t ⊔ zeroSchemeOfSection X L y := by
  simp only [tupleIdeal, Fin.univ_succ, Finset.sup_cons, Fin.cons_zero, Finset.sup_map,
    Function.comp_def, Fin.cons_succ, Function.Embedding.coeFn_mk]
  exact sup_comm _ _

theorem support_tupleIdeal (L : X.Modules) {c : ℕ} (s : Fin c → Γ(L, ⊤)) :
    ((tupleIdeal L s).support : Set X) = ⋂ i, zeroLocus L (s i) := by
  induction c with
  | zero => simp [tupleIdeal_zero]
  | succ c ih =>
    have hs : s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
    rw [hs, tupleIdeal_cons, Scheme.IdealSheafData.support_sup]
    ext x
    have := ih (Fin.tail s)
    simp only [TopologicalSpace.Closeds.coe_inf, Set.mem_inter_iff, Set.mem_iInter,
      Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] at this ⊢
    rw [this, Set.mem_iInter]
    exact and_comm

end KLOS.Bertini.Tuple

end
