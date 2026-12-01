module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Sigma
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2LeviDec

/-!
# `φ₆` of the elementary matrices in characteristic 2 (the `SU₆` embedding)

`gam a b` is the `E₆` root `ε_a - ε_b` of the `A₅` on the chain `[5,4,3,2,0]`.  In characteristic 2
(all signs `±1` vanish) `su6phi (1 + c E_{ab}) = x_{gam a b}(c)` for all `a ≠ b`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  Matrix
open scoped MatrixGroups commutatorElement

/-- the positive root `α_a + … + α_{b-1}` -/
@[expose] def gamPos (a b : Fin 6) : Fin (Tag.rank .E6) → ℤ :=
  ∑ r : Fin 5, if a.val ≤ r.val ∧ r.val + 1 ≤ b.val then Pi.single (su6Node r) 1 else 0

/-- the root `ε_a - ε_b` -/
@[expose] def gam (a b : Fin 6) : Fin (Tag.rank .E6) → ℤ :=
  if a.val < b.val then gamPos a b else -gamPos b a

theorem gam_isRoot : ∀ a b : Fin 6, a ≠ b → IsRoot .E6 (gam a b) := by
  intro a b hab
  rw [← mem_e6L_iff]
  revert a b
  unfold gam gamPos su6Node; decide +kernel

theorem gam_ne_zero : ∀ a b : Fin 6, a ≠ b → gam a b ≠ 0 := by
  unfold gam gamPos su6Node; decide +kernel

theorem gam_add : ∀ a m b : Fin 6, (a.val < m.val ∧ m.val < b.val) ∨ (b.val < m.val ∧ m.val < a.val) →
    gam a m + gam m b = gam a b := by
  unfold gam gamPos su6Node; decide +kernel

theorem gam_upper (i : Fin 5) : gam i.castSucc i.succ = Pi.single (su6Node i) 1 := by
  revert i; unfold gam gamPos su6Node; decide +kernel

theorem gam_lower (i : Fin 5) : gam i.succ i.castSucc = -Pi.single (su6Node i) 1 := by
  revert i; unfold gam gamPos su6Node; decide +kernel

variable {k : Type*} [Field k]

theorem commSign_char2 (h2 : (2 : k) = 0) (α β : Fin (Tag.rank .E6) → ℤ) :
    (e6Data_valid.commSign k α β : k) = 1 := by
  rcases e6Data_valid.commSign_eq_one_or k α β with h | h <;> rw [h]
  · simp
  · have : (-1 : k) = 1 := by linear_combination -h2
    simpa using this

theorem su6phi_tv6 (h2 : (2 : k) = 0) (a b : Fin 6) (hab : a ≠ b) (c : k) :
    su6phi k (tv6 a b hab c) = e6Data_valid.xm k (gam a b) c := by
  have step1 : ∀ (a b : Fin 6) (hab : a ≠ b), (a.val + 1 = b.val ∨ b.val + 1 = a.val) → ∀ c : k,
      su6phi k (tv6 a b hab c) = e6Data_valid.xm k (gam a b) c := by
    intro a b hab h c
    rcases h with h | h
    · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin 5, a = i.castSucc ∧ b = i.succ :=
        ⟨⟨a.val, by omega⟩, Fin.ext rfl, Fin.ext (by simp; omega)⟩
      rw [su6phi_upper, gam_upper]
    · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin 5, b = i.castSucc ∧ a = i.succ :=
        ⟨⟨b.val, by omega⟩, Fin.ext rfl, Fin.ext (by simp; omega)⟩
      rw [su6phi_lower, gam_lower]
  have comm : ∀ (a m b : Fin 6) (h1 : a ≠ m) (h2' : m ≠ b) (hab : a ≠ b) (c : k),
      ((a.val < m.val ∧ m.val < b.val) ∨ (b.val < m.val ∧ m.val < a.val)) →
      su6phi k (tv6 a m h1 c) = e6Data_valid.xm k (gam a m) c →
      su6phi k (tv6 m b h2' 1) = e6Data_valid.xm k (gam m b) 1 →
      su6phi k (tv6 a b hab c) = e6Data_valid.xm k (gam a b) c := by
    intro a m b h1 h2' hab c hord e1 e2
    have := comm_tv6 a m b h1 h2' hab c 1
    rw [mul_one] at this
    rw [← this, map_commutatorElement, e1, e2,
      e6Data_valid.commutator_xm_commSign k (gam_isRoot a m h1) (gam_isRoot m b h2')
        (by rw [gam_add a m b hord]; exact gam_ne_zero a b hab) (by rw [gam_add a m b hord]; exact gam_isRoot a b hab) c 1,
      gam_add a m b hord, commSign_char2 h2]
    simp
  have main : ∀ n : ℕ, ∀ (a b : Fin 6) (hab : a ≠ b),
      (a.val + n + 1 = b.val ∨ b.val + n + 1 = a.val) → ∀ c : k,
      su6phi k (tv6 a b hab c) = e6Data_valid.xm k (gam a b) c := by
    intro n
    induction n with
    | zero => intro a b hab h c; exact step1 a b hab (by simpa using h) c
    | succ n ih =>
      intro a b hab h c
      rcases h with h | h
      · have hm : a.val + 1 < 6 := by omega
        let m : Fin 6 := ⟨a.val + 1, hm⟩
        have hmv : m.val = a.val + 1 := rfl
        have h1 : a ≠ m := fun e => by have := congrArg Fin.val e; omega
        have h2' : m ≠ b := fun e => by have := congrArg Fin.val e; omega
        exact comm a m b h1 h2' hab c (Or.inl ⟨by omega, by omega⟩)
          (step1 a m h1 (Or.inl hmv.symm) c) (ih m b h2' (Or.inl (by omega)) 1)
      · have hm : 0 < a.val := by omega
        let m : Fin 6 := ⟨a.val - 1, by omega⟩
        have hmv : m.val = a.val - 1 := rfl
        have h1 : a ≠ m := fun e => by have := congrArg Fin.val e; omega
        have h2' : m ≠ b := fun e => by have := congrArg Fin.val e; omega
        exact comm a m b h1 h2' hab c (Or.inr ⟨by omega, by omega⟩)
          (step1 a m h1 (Or.inr (by omega)) c) (ih m b h2' (Or.inr (by omega)) 1)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact main (b.val - a.val - 1) a b hab (Or.inl (by omega)) c
  · exact main (a.val - b.val - 1) a b hab (Or.inr (by omega)) c

end CFSG.LeanEval.Ore.TwistedE6Core
