module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.GroupTheory.Index
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Finset.Card

/-!
A finite-dimensional vector space over a finite field `K` is not the union of at most `|K|` proper
subspaces.
-/

public section

namespace CFSG.LeanEval.Ore

open Module

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem card_mul_le_of_ne_top (U : Submodule K V) (hU : U ≠ ⊤) :
    Nat.card K * Nat.card U ≤ Nat.card V := by
  classical
  haveI : Finite V := Module.finite_of_finite K
  have h1 : Nat.card V = Nat.card (V ⧸ U) * Nat.card U := by
    rw [Submodule.card_eq_card_quotient_mul_card U, mul_comm]
  have hq : Nat.card K ≤ Nat.card (V ⧸ U) := by
    have hpos : 0 < finrank K (V ⧸ U) := by
      rw [Module.finrank_pos_iff]
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      apply hU
      rw [Submodule.Quotient.subsingleton_iff] at hn
      exact hn
    rw [Module.natCard_eq_pow_finrank (K := K) (V := V ⧸ U)]
    exact Nat.le_self_pow hpos.ne' _
  rw [h1]
  exact Nat.mul_le_mul_right _ hq

theorem exists_not_mem_iUnion {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ Nat.card K)
    (U : ι → Submodule K V) (hU : ∀ i, U i ≠ ⊤) : ∃ v : V, ∀ i, v ∉ U i := by
  classical
  haveI : Finite V := Module.finite_of_finite K
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite K
  by_contra hcon
  push Not at hcon
  rcases isEmpty_or_nonempty ι with hι0 | hne
  · obtain ⟨i, _⟩ := hcon 0
    exact hι0.elim i
  have hbound : ∀ i, Nat.card K * Nat.card (U i) ≤ Nat.card V :=
    fun i => card_mul_le_of_ne_top (U i) (hU i)
  have hq2 : 2 ≤ Nat.card K := Finite.one_lt_card
  set q := Nat.card K with hqdef
  set n := Nat.card V with hndef
  let S : ι → Finset V := fun i => (Finset.univ.filter (fun v => v ∈ U i)).erase 0
  have hcardS : ∀ i, (S i).card + 1 = Nat.card (U i) := by
    intro i
    have h0 : (0 : V) ∈ Finset.univ.filter (fun v => v ∈ U i) := by simp
    simp only [S]
    rw [Finset.card_erase_add_one h0, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcover : (Finset.univ.erase (0 : V)) ⊆ Finset.univ.biUnion S := by
    intro v hv
    obtain ⟨i, hi⟩ := hcon v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, by simp [S, hv, hi]⟩
  have h1 : n = (Finset.univ.erase (0 : V)).card + 1 := by
    rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, hndef, Nat.card_eq_fintype_card]
  have h2 : (Finset.univ.erase (0 : V)).card ≤ ∑ i, (S i).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h3 : ∀ i, q * (S i).card ≤ n - q := by
    intro i
    have := hbound i
    have := hcardS i
    have h4 : q * (S i).card + q = q * Nat.card (U i) := by rw [← hcardS i]; ring
    omega
  have h5 : q * ∑ i, (S i).card ≤ q * (n - q) := by
    rw [Finset.mul_sum]
    calc ∑ i, q * (S i).card ≤ ∑ _i : ι, (n - q) := Finset.sum_le_sum fun i _ => h3 i
      _ = Fintype.card ι * (n - q) := by simp
      _ ≤ q * (n - q) := Nat.mul_le_mul_right _ hι
  have h6 : ∑ i, (S i).card ≤ n - q := Nat.le_of_mul_le_mul_left h5 (by omega)
  have hnq : q ≤ n := by
    obtain ⟨i⟩ := hne
    have := hbound i
    have : 1 ≤ Nat.card (U i) := Nat.card_pos
    nlinarith
  omega

/-- A functional vanishing on `U`, equal to `1` at `x`, nonzero at `κ` and `r`
(`x, κ, r ∉ U`, `|K| ≥ 3`). -/
theorem exists_functional (U : Submodule K V) (x κ r : V) (hx : x ∉ U) (hκ : κ ∉ U) (hr : r ∉ U)
    (h3 : 3 ≤ Nat.card K) :
    ∃ φ : V →ₗ[K] K, (∀ u ∈ U, φ u = 0) ∧ φ x = 1 ∧ φ κ ≠ 0 ∧ φ r ≠ 0 := by
  classical
  let M := U.dualAnnihilator
  have hbad : ∀ v : V, v ∉ U → ∃ f : M, f.1 v ≠ 0 := by
    intro v hv
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hv
    exact ⟨⟨f, by
      rw [Submodule.mem_dualAnnihilator]; intro u hu; exact hle hu⟩, hf⟩
  let P : Fin 3 → Submodule K M := fun i =>
    LinearMap.ker ((Module.Dual.eval K V (![x, κ, r] i)).comp M.subtype)
  have hP : ∀ i, P i ≠ ⊤ := by
    intro i hi
    have hv : ![x, κ, r] i ∉ U := by fin_cases i <;> simpa
    obtain ⟨f, hf⟩ := hbad _ hv
    have : f ∈ P i := by rw [hi]; trivial
    exact hf this
  haveI : Module.Finite K M := inferInstance
  obtain ⟨f, hf⟩ := exists_not_mem_iUnion (K := K) (V := M) (ι := Fin 3) (by simpa using h3) P hP
  have h0 : f.1 x ≠ 0 := fun h => hf 0 (by simpa [P] using h)
  have h1 : f.1 κ ≠ 0 := fun h => hf 1 (by simpa [P] using h)
  have h2 : f.1 r ≠ 0 := fun h => hf 2 (by simpa [P] using h)
  refine ⟨(f.1 x)⁻¹ • f.1, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have := (Submodule.mem_dualAnnihilator _).1 f.2 u hu
    simp [this]
  · simp [h0]
  · simp [h1, h0]
  · simp [h2, h0]

end CFSG.LeanEval.Ore
