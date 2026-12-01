module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Expand1

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf: moving one slot past a block (permutation bookkeeping)

Labelled tuples `![A, H, M] ∘ L` with `L : Fin n → Fin 3`; `lab n a h = [0^a][1^h][2^…]`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsProper f]

/-- Label function `[0^a][1^h][2^…]`. -/
def lab (n a h : ℕ) : Fin n → Fin 3 := fun t =>
  if t.val < a then 0 else if t.val < a + h then 1 else 2

/-- The "moving" label function: `[0^a][1^j][2][1^{h-j}][2^…]`. -/
def labW (n a h j : ℕ) : Fin n → Fin 3 := fun t =>
  if t.val < a then 0 else if t.val < a + j then 1 else if t.val = a + j then 2
    else if t.val < a + h + 1 then 1 else 2

theorem labW_zero (n a h : ℕ) (ha : a < n) :
    labW n a h 0 = Function.update (lab n (a + 1) h) ⟨a, ha⟩ 2 := by
  funext t
  by_cases ht : t = ⟨a, ha⟩
  · subst ht; simp [labW]
  · rw [Function.update_of_ne ht]
    have : t.val ≠ a := fun e => ht (Fin.ext e)
    simp only [labW, lab]
    split_ifs <;> first | rfl | omega

theorem labW_self (n a h : ℕ) : labW n a h h = lab n a h := by
  funext t
  simp only [labW, lab]
  split_ifs <;> first | rfl | omega

theorem labW_succ (n a h j : ℕ) (hj : j < h) (hn : a + j + 1 < n) :
    labW n a h (j + 1) = labW n a h j ∘ Equiv.swap (⟨a + j, by omega⟩ : Fin n) ⟨a + j + 1, hn⟩ := by
  funext t
  by_cases h1 : t = (⟨a + j, by omega⟩ : Fin n)
  · subst h1
    simp only [Function.comp_apply, Equiv.swap_apply_left, labW]
    split_ifs <;> first | rfl | omega
  by_cases h2 : t = (⟨a + j + 1, hn⟩ : Fin n)
  · subst h2
    simp only [Function.comp_apply, Equiv.swap_apply_right, labW]
    split_ifs <;> first | rfl | omega
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have e1 : t.val ≠ a + j := fun e => h1 (Fin.ext e)
  have e2 : t.val ≠ a + j + 1 := fun e => h2 (Fin.ext e)
  simp only [labW]
  split_ifs <;> first | rfl | omega

theorem inum_labW (n : ℕ) (hn : topologicalKrullDim X ≤ n) (A H M : Inv X) (a h : ℕ) (hah : a + h + 1 ≤ n) :
    ∀ j ≤ h, inum f n hn (![A, H, M] ∘ labW n a h j) = inum f n hn (![A, H, M] ∘ labW n a h h) := by
  intro j hj
  induction' hd : h - j with e ih generalizing j
  · have : j = h := by omega
    subst this; rfl
  · have hj' : j < h := by omega
    have := ih (j + 1) (by omega) (by omega)
    rw [← this]
    rw [labW_succ n a h j hj' (by omega)]
    have := inum_perm (f := f) n hn (![A, H, M] ∘ labW n a h j)
      (Equiv.swap (⟨a + j, by omega⟩ : Fin n) ⟨a + j + 1, by omega⟩)
    rw [← this]
    rfl

end KLOS.P648.Hodge

end
