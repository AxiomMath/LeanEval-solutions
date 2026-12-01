module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Lines
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option maxSynthPendingDepth 3

/-!
# Uniqueness of the intersection point of two lines
-/

@[expose] public noncomputable section

universe u v

namespace KLOS

open Projectivization

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

lemma projCollinear_symm_rep {p q r : Projectivization K V} (hpq : p ≠ q) :
    ProjCollinear p q r ↔ r.rep ∈ Submodule.span K {p.rep, q.rep} := by
  rw [projCollinear_iff hpq, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩; exact ⟨a, b, h.symm⟩
  · rintro ⟨a, b, h⟩; exact ⟨a, b, h.symm⟩

/-- Two distinct lines meet in at most one point. -/
theorem col_unique {p q r s x y : Projectivization K V} (hpq : p ≠ q) (hrs : r ≠ s)
    (hn : ¬ (ProjCollinear p q r ∧ ProjCollinear p q s))
    (hx1 : ProjCollinear p q x) (hx2 : ProjCollinear r s x)
    (hy1 : ProjCollinear p q y) (hy2 : ProjCollinear r s y) : x = y := by
  classical
  rw [projCollinear_symm_rep hpq] at hx1 hy1
  simp only [projCollinear_symm_rep hpq] at hn
  rw [projCollinear_symm_rep hrs] at hx2 hy2
  set U := Submodule.span K {p.rep, q.rep} with hU
  set U' := Submodule.span K {r.rep, s.rep} with hU'
  have hdimU : Module.finrank K U = 2 := by
    have := finrank_span_eq_card (linearIndependent_pair_iff_ne.2 hpq)
    have hr : Set.range ![p.rep, q.rep] = {p.rep, q.rep} := by
      ext x; simp [Fin.exists_fin_two, eq_comm]; tauto
    rw [hr] at this
    simpa using this
  have hdimU' : Module.finrank K U' = 2 := by
    have := finrank_span_eq_card (linearIndependent_pair_iff_ne.2 hrs)
    have hr : Set.range ![r.rep, s.rep] = {r.rep, s.rep} := by
      ext x; simp [Fin.exists_fin_two, eq_comm]; tauto
    rw [hr] at this
    simpa using this
  haveI : FiniteDimensional K U := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional K U' := Module.finite_of_finrank_pos (by omega)
  have hnle : ¬ U' ≤ U := by
    intro hle
    apply hn
    exact ⟨hle (Submodule.subset_span (by simp : r.rep ∈ ({r.rep, s.rep} : Set V))),
      hle (Submodule.subset_span (by simp : s.rep ∈ ({r.rep, s.rep} : Set V)))⟩
  have hlt : U < U ⊔ U' := lt_of_le_of_ne le_sup_left (fun h => hnle (by
      have : U' ≤ U ⊔ U' := le_sup_right
      rwa [← h] at this))
  have h3 : Module.finrank K U < Module.finrank K ↥(U ⊔ U') :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have hinf : Module.finrank K ↥(U ⊓ U') ≤ 1 := by omega
  have hxm : x.rep ∈ U ⊓ U' := ⟨hx1, hx2⟩
  have hym : y.rep ∈ U ⊓ U' := ⟨hy1, hy2⟩
  haveI : FiniteDimensional K ↥(U ⊓ U') := Module.finite_of_finrank_pos (by
    have : (⟨x.rep, hxm⟩ : ↥(U ⊓ U')) ≠ 0 := fun h => x.rep_nonzero (by
      simpa using congrArg Subtype.val h)
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, this⟩)
  have hx0 : (⟨x.rep, hxm⟩ : ↥(U ⊓ U')) ≠ 0 := fun h => x.rep_nonzero (by
    simpa using congrArg Subtype.val h)
  have hfr : Module.finrank K ↥(U ⊓ U') = 1 :=
    le_antisymm hinf (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hx0⟩)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hx0).1 hfr ⟨y.rep, hym⟩
  have hc' : c • x.rep = y.rep := by simpa using congrArg Subtype.val hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact y.rep_nonzero (by simpa using hc'.symm)
  rw [← mk_rep x, ← mk_rep y, mk_eq_mk_iff]
  refine ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), ?_⟩
  rw [Units.smul_def, Units.val_mk0, ← hc', smul_smul, inv_mul_cancel₀ hc0, one_smul]

end KLOS

end
