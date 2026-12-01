module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.SetTheory.Cardinal.Finite

/-! # NS07 Lemma `subdirect` (i) and `|Aut T| ≤ |T|^c` (nodes `rc-subdirect`, `rc-autbound`)

Monomial automorphism of `V = I → A`: `(g x) s = a s (x (σ s))`.  `U = ∏ B_s`, `|B_s| = b`,
`g`-invariant.  For a `σ`-cycle of length `l`, the set `X = {v | [g,v] ∈ U}` restricted to the cycle
has `|B|^{l-1}|Y| ≤ b^{l-1} |A|` elements (NS07 proof, bijection `B^{l-1} × Y → X`), and the fibres of
`v ↦ v⁻¹ g(v)` are cosets of `C_V(g)`.  Taking the product over cycles:
`|C_V(g)| · |[g,V] ∩ U| ≤ |A|^p · b^{|I| - p}`, `p` = number of cycles (`Nat.card` of the `SameCycle` quotient). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {A : Type v} [Group A] [Finite A]

/-- The monomial map `(g x) s = a s (x (σ s))`. -/
def monoAct (σ : Equiv.Perm I) (a : I → MulAut A) (x : I → A) : I → A := fun s => a s (x (σ s))

omit [Finite A] in
theorem monoAct_mul (σ : Equiv.Perm I) (a : I → MulAut A) (x y : I → A) :
    monoAct σ a (x * y) = monoAct σ a x * monoAct σ a y := by
  funext s; simp [monoAct]

omit [Finite A] in
theorem monoAct_inv (σ : Equiv.Perm I) (a : I → MulAut A) (x : I → A) :
    monoAct σ a x⁻¹ = (monoAct σ a x)⁻¹ := by
  funext s; simp [monoAct]

omit [Finite A] in
/-- A point is determined by its values at cycle representatives and its commutator off them. -/
theorem eq_of_roots (σ : Equiv.Perm I) (a : I → MulAut A) (x x' : I → A)
    (hroot : ∀ c : Quotient (Equiv.Perm.SameCycle.setoid σ), x c.out = x' c.out)
    (hy : ∀ s, s ∉ Set.range (Quotient.out : Quotient (Equiv.Perm.SameCycle.setoid σ) → I) →
      (x⁻¹ * monoAct σ a x) s = (x'⁻¹ * monoAct σ a x') s) : x = x' := by
  have key : ∀ n : ℕ, ∀ s, (σ ^ n) s ∈ Set.range
      (Quotient.out : Quotient (Equiv.Perm.SameCycle.setoid σ) → I) → x s = x' s := by
    intro n
    induction n with
    | zero =>
      rintro s ⟨c, hc⟩
      simp only [pow_zero, Equiv.Perm.coe_one, id] at hc
      subst hc; exact hroot c
    | succ n ih =>
      intro s hs
      by_cases hr : s ∈ Set.range
          (Quotient.out : Quotient (Equiv.Perm.SameCycle.setoid σ) → I)
      · obtain ⟨c, rfl⟩ := hr; exact hroot c
      · have h1 := hy s hr
        have h2 : x (σ s) = x' (σ s) := ih (σ s) (by
          rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hs)
        simp only [Pi.mul_apply, Pi.inv_apply, monoAct] at h1
        rw [h2] at h1
        exact inv_injective (mul_right_cancel h1)
  funext s
  have : Equiv.Perm.SameCycle σ s (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) s).out :=
    (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) s).symm
  obtain ⟨n, hn⟩ := this.exists_nat_pow_eq
  exact key n s ⟨_, hn.symm⟩

theorem card_fix_mul_card_comm_le (σ : Equiv.Perm I) (a : I → MulAut A) (B : I → Subgroup A)
    (b : ℕ) (hb : ∀ s, Nat.card (B s) = b)
    (hBinv : ∀ s, ∀ x ∈ B (σ s), a s x ∈ B s) :
    Nat.card {x : I → A // monoAct σ a x = x} *
        Nat.card {y : I → A // (∃ x, y = x⁻¹ * monoAct σ a x) ∧ ∀ s, y s ∈ B s} ≤
      Nat.card A ^ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) *
        b ^ (Fintype.card I - Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
  classical
  set Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  set N := {s : I // s ∉ Set.range (Quotient.out : Q → I)}
  let F := {x : I → A // monoAct σ a x = x}
  let R := {y : I → A // (∃ x, y = x⁻¹ * monoAct σ a x) ∧ ∀ s, y s ∈ B s}
  have hex : ∀ y : R, ∃ x : I → A, y.1 = x⁻¹ * monoAct σ a x := fun y => y.2.1
  choose xs hxs using hex
  let Φ : F × R → (Q → A) × ((s : N) → B s.1) := fun p =>
    (fun c => (p.1.1 * xs p.2) c.out,
     fun s => ⟨p.2.1 s.1, p.2.2.2 s.1⟩)
  have hy : ∀ p : F × R, (p.1.1 * xs p.2)⁻¹ * monoAct σ a (p.1.1 * xs p.2) = p.2.1 := by
    intro p
    rw [monoAct_mul, p.1.2, hxs p.2, mul_inv_rev]
    rw [mul_assoc, inv_mul_cancel_left]
  have hinj : Function.Injective Φ := by
    intro p q h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hx : p.1.1 * xs p.2 = q.1.1 * xs q.2 := by
      apply eq_of_roots σ a
      · intro c; exact congrFun h1 c
      · intro s hs
        rw [hy p, hy q]
        exact congrArg Subtype.val (congrFun h2 ⟨s, hs⟩)
    have hyy : p.2 = q.2 := by
      apply Subtype.ext
      rw [← hy p, ← hy q, hx]
    have : p.1.1 = q.1.1 := by
      rw [hyy] at hx; exact mul_right_cancel hx
    exact Prod.ext (Subtype.ext this) hyy
  have hle := Nat.card_le_card_of_injective Φ hinj
  rw [Nat.card_prod] at hle
  refine hle.trans ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_pi]
  simp only [hb, Finset.prod_const, Finset.card_univ]
  have hN : Nat.card N = Fintype.card I - Nat.card Q := by
    have h1 : Nat.card (Set.range (Quotient.out : Q → I)) = Nat.card Q :=
      (Nat.card_range_of_injective Quotient.out_injective)
    have h2 : Nat.card (Set.range (Quotient.out : Q → I)) + Nat.card N = Fintype.card I := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_sum]
      exact Nat.card_congr (Equiv.Set.sumCompl (Set.range (Quotient.out : Q → I)))
    omega
  rw [← hN, Nat.card_eq_fintype_card (α := N)]

end NikolovSegal.RelComm
