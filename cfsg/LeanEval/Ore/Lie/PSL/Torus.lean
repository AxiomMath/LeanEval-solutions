module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Int.Interval
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Distinct torus elements with product one

`exists_distinct_prod_one`: a finite cyclic group of order `> n` contains `n` pairwise distinct
elements with product `1`.  Used to choose the eigenvalues of a regular diagonalisable element
of `SL_n` over a large field.
-/

public section

namespace CFSG.LeanEval.Ore

open Finset

/-- `n` pairwise distinct elements of a finite cyclic group of order `> n` with product `1`. -/
theorem exists_distinct_prod_one {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G] (n : ℕ)
    (h : n + 1 ≤ Fintype.card G) :
    ∃ d : Fin n → G, Function.Injective d ∧ ∏ i, d i = 1 := by
  classical
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf ζ = Fintype.card G := by rw [← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hζ
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have hI : ∑ z ∈ Finset.Icc (-(k : ℤ)) k, z = 0 := by
    have h1 : ∑ z ∈ Finset.Icc (-(k : ℤ)) k, z = ∑ z ∈ Finset.Icc (-(k : ℤ)) k, (-z) := by
      refine Finset.sum_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_ <;> intro z hz <;>
        simp at hz ⊢ <;> omega
    rw [Finset.sum_neg_distrib] at h1
    omega
  have hIc : (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := by
    simp; omega
  obtain ⟨S, hSsum, hScard, hSb⟩ : ∃ S : Finset ℤ, ∑ z ∈ S, z = 0 ∧ S.card = n ∧
      ∀ z ∈ S, -(k : ℤ) ≤ z ∧ z ≤ k := by
    rcases hk with hk | hk
    · refine ⟨(Finset.Icc (-(k : ℤ)) k).erase 0, ?_, ?_, ?_⟩
      · rw [Finset.sum_erase _ (by simp), hI]
      · have hk0 : k ≠ 0 ∨ k = 0 := by omega
        rw [Finset.card_erase_of_mem (by simp), hIc]; omega
      · intro z hz; simpa using (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hz))
    · exact ⟨Finset.Icc (-(k : ℤ)) k, hI, by rw [hIc]; omega, fun z hz => Finset.mem_Icc.1 hz⟩
  let e : S ≃ Fin n := Finset.equivFinOfCardEq hScard
  have hinj : Function.Injective (fun z : S => ζ ^ (z : ℤ)) := by
    intro z z' hzz
    simp only at hzz
    have h1 := (zpow_eq_zpow_iff_modEq (x := ζ) (m := (z : ℤ)) (n := (z' : ℤ))).1 hzz
    rw [hord] at h1
    have b1 := hSb z z.2
    have b2 := hSb z' z'.2
    apply Subtype.ext
    have : (Fintype.card G : ℤ) ∣ (z' : ℤ) - z := (Int.modEq_iff_dvd.1 h1)
    obtain ⟨c, hc⟩ := this
    have hm : (k : ℤ) * 2 < Fintype.card G := by omega
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · nlinarith
    · simp [hc0] at hc; omega
    · nlinarith
  refine ⟨fun i => ζ ^ ((e.symm i : S) : ℤ), ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (hinj hij)
  · rw [Fintype.prod_equiv e.symm (fun i => ζ ^ ((e.symm i : S) : ℤ)) (fun z : S => ζ ^ (z : ℤ)) (fun _ => rfl)]
    rw [Finset.prod_coe_sort S (fun z : ℤ => ζ ^ z)]
    have key : ∀ T : Finset ℤ, ∏ z ∈ T, ζ ^ z = ζ ^ (∑ z ∈ T, z) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]
    rw [key, hSsum, zpow_zero]

end CFSG.LeanEval.Ore
