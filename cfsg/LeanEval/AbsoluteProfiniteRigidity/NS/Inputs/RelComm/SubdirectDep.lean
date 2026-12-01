module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Subdirect
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Dependent version of NS07 Lemma `subdirect` (i)

Same as `card_fix_mul_card_comm_le`, but the coordinate groups `A s` may vary with `s`
(`a s : A (σ s) →* A s`), and the bound is `∏_{cycles} |A (root)| · b^{|I| - #cycles}`.
This is needed for blocks `A_c = ∏_{i ∈ c} T i` and for the type-3 diagonal bound. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {A : I → Type v} [∀ s, Group (A s)]

/-- Dependent monomial map `(g x) s = a s (x (σ s))`. -/
def monoActDep (σ : Equiv.Perm I) (a : ∀ s, A (σ s) →* A s) (x : ∀ s, A s) : ∀ s, A s :=
  fun s => a s (x (σ s))

theorem monoActDep_mul (σ : Equiv.Perm I) (a : ∀ s, A (σ s) →* A s) (x y : ∀ s, A s) :
    monoActDep σ a (x * y) = monoActDep σ a x * monoActDep σ a y := by
  funext s; simp [monoActDep]

theorem eq_of_roots_dep (σ : Equiv.Perm I) (a : ∀ s, A (σ s) →* A s) (x x' : ∀ s, A s)
    (hroot : ∀ c : Quotient (Equiv.Perm.SameCycle.setoid σ), x c.out = x' c.out)
    (hy : ∀ s, s ∉ Set.range (Quotient.out : Quotient (Equiv.Perm.SameCycle.setoid σ) → I) →
      (x⁻¹ * monoActDep σ a x) s = (x'⁻¹ * monoActDep σ a x') s) : x = x' := by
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
        simp only [Pi.mul_apply, Pi.inv_apply, monoActDep] at h1
        rw [h2] at h1
        exact inv_injective (mul_right_cancel h1)
  funext s
  have : Equiv.Perm.SameCycle σ s (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) s).out :=
    (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) s).symm
  obtain ⟨n, hn⟩ := this.exists_nat_pow_eq
  exact key n s ⟨_, hn.symm⟩

variable [∀ s, Finite (A s)]

theorem card_fix_mul_card_comm_le_dep (σ : Equiv.Perm I) (a : ∀ s, A (σ s) →* A s)
    (B : ∀ s, Subgroup (A s)) (b : ℕ) (hb : ∀ s, Nat.card (B s) = b)
    (hBinv : ∀ s, ∀ x ∈ B (σ s), a s x ∈ B s) :
    Nat.card {x : ∀ s, A s // monoActDep σ a x = x} *
        Nat.card {y : ∀ s, A s // (∃ x, y = x⁻¹ * monoActDep σ a x) ∧ ∀ s, y s ∈ B s} ≤
      (∏ᶠ c : Quotient (Equiv.Perm.SameCycle.setoid σ), Nat.card (A c.out)) *
        b ^ (Fintype.card I - Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
  classical
  set Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  set N := {s : I // s ∉ Set.range (Quotient.out : Q → I)}
  let F := {x : ∀ s, A s // monoActDep σ a x = x}
  let R := {y : ∀ s, A s // (∃ x, y = x⁻¹ * monoActDep σ a x) ∧ ∀ s, y s ∈ B s}
  have hex : ∀ y : R, ∃ x : ∀ s, A s, y.1 = x⁻¹ * monoActDep σ a x := fun y => y.2.1
  choose xs hxs using hex
  let Φ : F × R → ((c : Q) → A c.out) × ((s : N) → B s.1) := fun p =>
    (fun c => (p.1.1 * xs p.2) c.out,
     fun s => ⟨p.2.1 s.1, p.2.2.2 s.1⟩)
  have hy : ∀ p : F × R, (p.1.1 * xs p.2)⁻¹ * monoActDep σ a (p.1.1 * xs p.2) = p.2.1 := by
    intro p
    rw [monoActDep_mul, p.1.2, hxs p.2, mul_inv_rev]
    rw [mul_assoc, inv_mul_cancel_left]
  have hinj : Function.Injective Φ := by
    intro p q h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hx : p.1.1 * xs p.2 = q.1.1 * xs q.2 := by
      apply eq_of_roots_dep σ a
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
  haveI : Fintype Q := Fintype.ofFinite Q
  rw [Nat.card_prod, Nat.card_pi, Nat.card_pi, finprod_eq_prod_of_fintype]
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
