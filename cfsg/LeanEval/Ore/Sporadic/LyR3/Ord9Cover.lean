module

public import LeanEval.Ore.Sporadic.LyR3.Ord9J
public import LeanEval.Ore.Sporadic.LyR3.W33
public import Mathlib.GroupTheory.Sylow

/-!
# Ly, order 9: every element of order 9 of `J` is a commutator

A Sylow 3-subgroup of `M = C(x₁)` has order `3^7 = |J|_3`, hence is a Sylow 3-subgroup of `J`;
every element of order 9 is conjugate into it, and the elements of order 9 of `M` are commutators
(`comm_ord9_of_mem_M`).
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open Subgroup CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

theorem factorization_three_J : (Nat.card J).factorization 3 = 7 := by
  rw [card_J_w33]
  have hp : Nat.Prime 3 := by norm_num
  have h1 : 3 ^ 7 ∣ 51765179004000000 := by norm_num
  have h2 : ¬ 3 ^ 8 ∣ 51765179004000000 := by norm_num
  have a := (hp.pow_dvd_iff_le_factorization (by norm_num : (51765179004000000 : ℕ) ≠ 0)).1 h1
  have b : ¬ 8 ≤ (51765179004000000 : ℕ).factorization 3 :=
    fun h => h2 ((hp.pow_dvd_iff_le_factorization (by norm_num)).2 h)
  omega

theorem factorization_three_M : (Nat.card ↥(centralizer ({x1J} : Set J))).factorization 3 = 7 := by
  rw [card_C_x1]
  have hp : Nat.Prime 3 := by norm_num
  have h1 : 3 ^ 7 ∣ 2694384000 := by norm_num
  have h2 : ¬ 3 ^ 8 ∣ 2694384000 := by norm_num
  have a := (hp.pow_dvd_iff_le_factorization (by norm_num : (2694384000 : ℕ) ≠ 0)).1 h1
  have b : ¬ 8 ≤ (2694384000 : ℕ).factorization 3 :=
    fun h => h2 ((hp.pow_dvd_iff_le_factorization (by norm_num)).2 h)
  omega

/-- every element of order 9 of `J` is conjugate into `C(x₁)` -/
theorem exists_conj_mem_M {g : J} (h9 : orderOf g = 9) :
    ∃ x : J, x * g * x⁻¹ ∈ centralizer ({x1J} : Set J) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Finite J := Nat.finite_of_card_ne_zero (by rw [card_J_w33]; norm_num)
  haveI : Finite ↥(centralizer ({x1J} : Set J)) := inferInstance
  obtain ⟨P⟩ : Nonempty (Sylow 3 ↥(centralizer ({x1J} : Set J))) := inferInstance
  have hP : Nat.card P = 3 ^ 7 := by
    rw [Sylow.card_eq_multiplicity, factorization_three_M]
  let Q0 : Subgroup J := (P : Subgroup ↥(centralizer ({x1J} : Set J))).map (centralizer ({x1J} : Set J)).subtype
  have hQ0 : Nat.card Q0 = 3 ^ (Nat.card J).factorization 3 := by
    rw [factorization_three_J]
    have hinj : Function.Injective (centralizer ({x1J} : Set J)).subtype :=
      Subgroup.subtype_injective _
    rw [← hP]
    exact Subgroup.card_map_of_injective hinj
  let Q : Sylow 3 J := Sylow.ofCard Q0 hQ0
  have hpg : IsPGroup 3 (zpowers g) := by
    refine IsPGroup.of_card (n := 2) ?_
    rw [Nat.card_zpowers, h9]; norm_num
  obtain ⟨R, hR⟩ := IsPGroup.exists_le_sylow hpg
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq (↥J) Q R
  have hgR : g ∈ (R : Subgroup J) := hR (mem_zpowers g)
  rw [← hh, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hgR
  refine ⟨h⁻¹, ?_⟩
  have hgQ : (MulAut.conj h)⁻¹ • g ∈ (Q : Subgroup J) := hgR
  obtain ⟨y, -, hy⟩ := (Subgroup.mem_map).1 hgQ
  have e : (MulAut.conj h)⁻¹ • g = h⁻¹ * g * h⁻¹⁻¹ := by
    simp [MulAut.smul_def, MulAut.conj_symm_apply]
  rw [← e, ← hy]
  exact y.2

/-- **order 9 in `Ly`**: every element of order 9 is a commutator -/
theorem w9 : ∀ g : J, orderOf g = 9 → g ∈ commutatorSet J := by
  intro g h9
  obtain ⟨x, hx⟩ := exists_conj_mem_M h9
  have h9' : orderOf (x * g * x⁻¹) = 9 := by
    rw [← h9]; exact ((MulAut.conj x).orderOf_eq g)
  have := comm_ord9_of_mem_M hx h9'
  exact mem_commutatorSet_conj (c := x) this

end CFSG.LeanEval.Ore.LyR3
