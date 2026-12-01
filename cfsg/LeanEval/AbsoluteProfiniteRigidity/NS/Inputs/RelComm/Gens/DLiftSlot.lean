module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-! # GENS: D-lifting, slot bookkeeping -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

theorem exists_gen_tuple {Q : Type u} [Group Q] (s : Finset Q) {L : ℕ} (hs : s.card ≤ L)
    (hg : Subgroup.closure (s : Set Q) = ⊤) : ∃ g : Fin L → Q, Subgroup.closure (Set.range g) = ⊤ := by
  classical
  refine ⟨fun i => if h : i.1 < s.card then (s.equivFin.symm ⟨i.1, h⟩ : Q) else 1, ?_⟩
  rw [eq_top_iff, ← hg, Subgroup.closure_le]
  intro q hq
  apply Subgroup.subset_closure
  refine ⟨⟨(s.equivFin ⟨q, hq⟩).1, lt_of_lt_of_le (s.equivFin ⟨q, hq⟩).2 hs⟩, ?_⟩
  simp

theorem inj_aux {c0 k k' i i' : ℕ} (hk : k < c0) (hk' : k' < c0)
    (h : k + c0 * i = k' + c0 * i') : k = k' ∧ i = i' := by
  have hpos : 0 < c0 := by omega
  have h1 : (k + c0 * i) % c0 = (k' + c0 * i') % c0 := by rw [h]
  have h2 : (k + c0 * i) / c0 = (k' + c0 * i') / c0 := by rw [h]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt hk'] at h1
  rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hk,
    Nat.div_eq_of_lt hk'] at h2
  exact ⟨h1, by simpa using h2⟩

/-- The slot (in `Fin (k₁ * (1 + c0 * r))`) of the `k`-th twist of the `(i₀, j₀)`-th generator. -/
def slotIdx (r k₁ c0 : ℕ) (p : Fin r × Fin k₁ × Fin c0) : Fin (k₁ * (1 + c0 * r)) :=
  finProdFinEquiv (p.2.1, ⟨1 + (p.2.2.1 + c0 * p.1.1), by
    have h1 := p.2.2.2
    have h2 : c0 * (p.1.1 + 1) ≤ c0 * r := Nat.mul_le_mul_left _ p.1.2
    rw [Nat.mul_succ] at h2
    show 1 + (p.2.2.1 + c0 * p.1.1) < 1 + c0 * r
    have h1' : p.2.2.1 < c0 := h1
    linarith⟩)

theorem slotIdx_injective (r k₁ c0 : ℕ) : Function.Injective (slotIdx r k₁ c0) := by
  intro p p' h
  have h1 := finProdFinEquiv.injective h
  have h2 : p.2.1 = p'.2.1 := (Prod.mk.inj h1).1
  have h3 := congrArg Fin.val (Prod.mk.inj h1).2
  simp only at h3
  obtain ⟨hk, hi⟩ := inj_aux p.2.2.2 p'.2.2.2 (by linarith : p.2.2.1 + c0 * p.1.1 = p'.2.2.1 + c0 * p'.1.1)
  exact Prod.ext (Fin.ext hi) (Prod.ext h2 (Fin.ext hk))

theorem slotIdx_ne (r k₁ c0 : ℕ) (p : Fin r × Fin k₁ × Fin c0) (j : Fin k₁) :
    slotIdx r k₁ c0 p ≠ finProdFinEquiv (j, (⟨0, by omega⟩ : Fin (1 + c0 * r))) := by
  intro h
  have h1 := finProdFinEquiv.injective h
  have := congrArg Fin.val (Prod.mk.inj h1).2
  simp at this

end NikolovSegal.RelComm
