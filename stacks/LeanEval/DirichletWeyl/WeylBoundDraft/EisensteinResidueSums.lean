module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinResidueSums

open Complex CompleteCharacterSum

/-- Residue sums use the complete standard set of natural representatives. -/
theorem sum_zmod_eq_range (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    (∑ a : ZMod M, f a) = ∑ a ∈ Finset.range M, f (a : ZMod M) := by
  rw [← (ZMod.finEquiv M).toEquiv.sum_comp]
  have he (a : Fin M) : ZMod.finEquiv M a = (a.val : ZMod M) := by
    cases M with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ M =>
      apply ZMod.val_injective
      change a.val = a.val % (M+1)
      exact (Nat.mod_eq_of_lt a.isLt).symm
  change (∑ a : Fin M, f (ZMod.finEquiv M a)) = _
  simp only [he]
  exact Fin.sum_univ_eq_sum_range (fun a : ℕ => f (a : ZMod M)) M

theorem sum_range_blocks (q r : ℕ) (f : ℕ → ℂ) :
    (∑ a ∈ Finset.range (q*r), f a) =
      ∑ k ∈ Finset.range r, ∑ a ∈ Finset.range q, f (a+q*k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ,ih]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    omega

/-- Every residue modulo q occurs exactly r times modulo q*r. -/
theorem sum_range_lift (q r : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (∑ a ∈ Finset.range (q*r), f (a : ZMod q)) = (r : ℂ)*∑ a : ZMod q, f a := by
  rw [sum_range_blocks]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
  rw [← sum_zmod_eq_range]
  simp

/-- Exact compatibility of the standard additive characters under modulus scaling. -/
theorem stdAddChar_scale (M k : ℕ) [NeZero M] [NeZero k] (n : ℤ) :
    ZMod.stdAddChar ((n*(k : ℤ) : ℤ) : ZMod (M*k)) =
      ZMod.stdAddChar (n : ZMod M) := by
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

/-- The actual positive-phase finite Fourier transform. -/
def gaussTransform {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (n : ℤ) : ℂ :=
  ∑ a : ZMod q, f a * ZMod.stdAddChar ((n : ZMod q)*a)

/-- Exact periodization at a divisible signed frequency. -/
theorem inducedFourier_multiple {q r : ℕ} [NeZero q] [NeZero r]
    (f : ZMod q → ℂ) (m : ℤ) :
    inducedFourier (r := r) f ((m*(r : ℤ) : ℤ) : ZMod (q*r)) =
      (r : ℂ)*gaussTransform f m := by
  rw [inducedFourier,sum_zmod_eq_range]
  simp only [map_natCast]
  have he (a : ℕ) :
      ZMod.stdAddChar (((m*(r : ℤ) : ℤ) : ZMod (q*r))*(a : ZMod (q*r))) =
        ZMod.stdAddChar ((m : ZMod q)*(a : ZMod q)) := by
    have hr : ((m*(r : ℤ) : ℤ) : ZMod (q*r))*(a : ZMod (q*r)) =
        ((m*(a : ℤ)*(r : ℤ) : ℤ) : ZMod (q*r)) := by push_cast; ring
    rw [hr,stdAddChar_scale]
    congr 1
    push_cast
    rfl
  simp_rw [he]
  exact sum_range_lift q r (fun a => f a*ZMod.stdAddChar ((m : ZMod q)*a))

/-- Both signs and all induced (including imprimitive) functions are included. -/
theorem inducedFourier_formula {q r : ℕ} [NeZero q] [NeZero r]
    (f : ZMod q → ℂ) (n : ℤ) :
    inducedFourier (r := r) f (n : ZMod (q*r)) =
      if r ∣ n.natAbs then (r : ℂ)*gaussTransform f (n/(r : ℤ)) else 0 := by
  classical
  by_cases hr : r ∣ n.natAbs
  · rw [ite_eq_left hr]
    have hd : (r : ℤ) ∣ n := Int.natCast_dvd.mpr hr
    have he := inducedFourier_multiple (r := r) f (n/(r : ℤ))
    rw [Int.ediv_mul_cancel hd] at he
    exact he
  · rw [ite_eq_right hr]
    apply inducedFourier_eq_zero
    change ZMod.castHom (dvd_mul_left r q) (ZMod r) (n : ZMod (q*r)) ≠ 0
    rw [map_intCast]
    intro h
    exact hr (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd n r).mp h))

/-- Exact reindexing of the multiples in a complete interval. -/
theorem sum_range_multiples (L k : ℕ) (hk : 0 < k) (f : ℕ → ℂ) :
    (∑ a ∈ Finset.range (k*L), if k ∣ a then f a else 0) =
      ∑ b ∈ Finset.range L, f (k*b) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun b _ => k*b)
  · intro b hb
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) hk,dvd_mul_right k b⟩
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hk hab
  · intro a ha
    obtain ⟨ha,hka⟩ := Finset.mem_filter.mp ha
    refine ⟨a/k,?_,Nat.mul_div_cancel' hka⟩
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    simpa only [Nat.mul_comm] using Finset.mem_range.mp ha
  · intro b hb
    rfl

end DirichletWeylBound.EisensteinResidueSums
