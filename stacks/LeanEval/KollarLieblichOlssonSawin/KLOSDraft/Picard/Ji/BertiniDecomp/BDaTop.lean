module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Dimension zero subspaces of T0 noetherian spaces are finite (helper for `BertiniDecomp`)
-/

@[expose] public noncomputable section

open TopologicalSpace Topology Set Order

namespace KLOS.Ji.BDa

theorem eq_of_le_of_dim_le_zero {Y : Type*} [TopologicalSpace Y]
    (hdim : topologicalKrullDim Y ≤ 0) {a b : IrreducibleCloseds Y} (hab : a ≤ b) : a = b := by
  by_contra hne
  have hlt : a < b := lt_of_le_of_ne hab hne
  have h1 : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Y := by
    have := LTSeries.length_le_krullDim
      (LTSeries.mk 1 (![a, b] : Fin 2 → IrreducibleCloseds Y) (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]))
    unfold topologicalKrullDim
    exact this
  exact absurd (h1.trans hdim) (by decide)

/-- In a T0 space of topological Krull dimension `≤ 0`, an irreducible component is a subsingleton. -/
theorem subsingleton_of_dim_le_zero_irreducible {Y : Type*} [TopologicalSpace Y] [T0Space Y]
    (hdim : topologicalKrullDim Y ≤ 0) {C : Set Y} (hC : C ∈ irreducibleComponents Y) :
    C.Subsingleton := by
  have hCc : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  have key : ∀ x ∈ C, closure ({x} : Set Y) = C := by
    intro x hx
    have := eq_of_le_of_dim_le_zero hdim
      (a := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩)
      (b := ⟨C, hC.1, hCc⟩) (closure_minimal (by simpa using hx) hCc)
    exact congrArg (fun s : IrreducibleCloseds Y => (s : Set Y)) this
  intro x hx y hy
  have h1 : closure ({x} : Set Y) = closure {y} := (key x hx).trans (key y hy).symm
  exact (inseparable_iff_closure_eq.2 h1).eq

theorem finite_of_dim_le_zero {Y : Type*} [TopologicalSpace Y] [T0Space Y] [NoetherianSpace Y]
    (hdim : topologicalKrullDim Y ≤ 0) : Finite Y := by
  have : (Set.univ : Set Y).Finite := by
    rw [← sUnion_irreducibleComponents]
    exact (NoetherianSpace.finite_irreducibleComponents).sUnion fun C hC =>
      (subsingleton_of_dim_le_zero_irreducible hdim hC).finite
  exact Set.finite_univ_iff.1 this

theorem exists_nat_of_lt {a : WithBot ℕ∞} {b : ℕ} (hbot : a ≠ ⊥) (h : a < (b : WithBot ℕ∞)) :
    ∃ d : ℕ, a = (d : WithBot ℕ∞) ∧ d < b := by
  induction a using WithBot.recBotCoe with
  | bot => exact absurd rfl hbot
  | coe x =>
    induction x using ENat.recTopCoe with
    | top => exact absurd (WithBot.coe_lt_coe.1 (by exact_mod_cast h)) (by simp)
    | coe y => exact ⟨y, rfl, by exact_mod_cast h⟩

theorem topologicalKrullDim_ne_bot {Y : Type*} [TopologicalSpace Y] [Nonempty Y] :
    topologicalKrullDim Y ≠ ⊥ := by
  intro h
  have := krullDim_eq_bot_iff.mp h
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact this.false ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩

end KLOS.Ji.BDa

end
