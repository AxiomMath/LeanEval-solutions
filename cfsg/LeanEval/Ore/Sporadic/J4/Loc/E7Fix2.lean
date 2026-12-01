module

public import LeanEval.Ore.Sporadic.J4.Loc.E7Fix

/-!
# The stabiliser `S0` of `q0` in `H`: elements `x y z r` and the `S0`-class bound

`K = {s ∈ S0 | s ~_H x7}` has `|K| · 42 ≤ |S0|` (`ConjBound`).
-/

public section

namespace CertificateChecks.KernelJ4Count

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.GLQ MulAction
open CFSG.KC.J4Slp CFSG.KS.SporSch.J4B CFSG.KC.J4Q CFSG.KD.J4Q
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch
open CFSG.LeanEval.Ore.J4Loc CFSG.LeanEval.Ore.Cyclic

theorem q0_orbit : (orbit H q0).ncard = 15180 := (fix_cases7 q0_mem fix_x7).resolve_left q0_ne_v

theorem card_S0 : Nat.card (stabilizer H q0) = 33030144 := by
  have := stab_mul_sz q0
  rw [q0_orbit] at this
  exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 15180)
    (this.trans (by norm_num : 501397585920 = 33030144 * 15180))

section Elts

/-- group-level generic lemma: `x^j ~ x` with `j ∈ {3,5,6}` gives a conjugation `x ↦ x⁻¹` -/
theorem inv_conj_of_pow {G : Type*} [Group G] {x r c : G} (hx : x ^ 7 = 1) (hr : r * x * r⁻¹ = x ^ 2)
    {j : ℕ} (hc : c * x * c⁻¹ = x ^ j) (hj : j = 3 ∨ j = 5 ∨ j = 6) :
    ∃ d : G, d ∈ Subgroup.closure ({r, c} : Set G) ∧ d * x * d⁻¹ = x⁻¹ := by
  have h6 : x ^ 6 = x⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact hx
  have cp : ∀ (g : G) (k m : ℕ), g * x * g⁻¹ = x ^ k → g * x ^ m * g⁻¹ = x ^ (k * m) := by
    intro g k m h
    rw [← conj_pow, h, ← pow_mul]
  have hr' : ∀ m : ℕ, r * x ^ m * r⁻¹ = x ^ (2 * m) := fun m => cp r 2 m hr
  have hrm : r ∈ Subgroup.closure ({r, c} : Set G) := Subgroup.subset_closure (by simp)
  have hcm : c ∈ Subgroup.closure ({r, c} : Set G) := Subgroup.subset_closure (by simp)
  rcases hj with rfl | rfl | rfl
  · refine ⟨c * r, Subgroup.mul_mem _ hcm hrm, ?_⟩
    calc c * r * x * (c * r)⁻¹ = c * (r * x * r⁻¹) * c⁻¹ := by group
      _ = c * x ^ 2 * c⁻¹ := by rw [hr]
      _ = x ^ (3 * 2) := cp c 3 2 hc
      _ = x⁻¹ := h6
  · refine ⟨c * r * r, Subgroup.mul_mem _ (Subgroup.mul_mem _ hcm hrm) hrm, ?_⟩
    calc c * r * r * x * (c * r * r)⁻¹ = c * (r * (r * x * r⁻¹) * r⁻¹) * c⁻¹ := by group
      _ = c * (r * x ^ 2 * r⁻¹) * c⁻¹ := by rw [hr]
      _ = c * x ^ 4 * c⁻¹ := by rw [hr' 2]
      _ = x ^ (5 * 4) := cp c 5 4 hc
      _ = x⁻¹ := by
        rw [show 5 * 4 = 7 * 2 + 6 by norm_num, pow_add, pow_mul, hx, one_pow, one_mul, h6]
  · exact ⟨c, hcm, by rw [hc, h6]⟩

end Elts

end CertificateChecks.KernelJ4Count
