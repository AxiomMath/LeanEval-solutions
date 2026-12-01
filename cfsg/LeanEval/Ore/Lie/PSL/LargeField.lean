module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import LeanEval.Ore.Lie.PSL.Sourour
public import LeanEval.Ore.Lie.PSL.Diag
public import LeanEval.Ore.Lie.PSL.Torus
public import LeanEval.Ore.Lie.PSL.SmallField.Thompson

/-!
# `PSL_n(K)`, large fields

`ore_PSL_largeField`: for `n ≥ 3` and `|K| ≥ n + 1`, every element of `PSL_n(K)` is a commutator.
Route: pick a regular diagonalisable element with prescribed eigenvalues (`PSL.Torus`,
`PSL.Diag`) and apply the Sourour-style Gauss decomposition (`PSL.Sourour`) with the criterion
of Ellers–Gordeev.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix
open scoped commutatorElement

theorem conj_mul_aux {n : ℕ} {K : Type*} [Field K] (P : (Matrix (Fin n) (Fin n) K)ˣ)
    (X Y : Matrix (Fin n) (Fin n) K) :
    (P : Matrix (Fin n) (Fin n) K) * (X * Y) * ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
      Matrix (Fin n) (Fin n) K) =
    ((P : Matrix (Fin n) (Fin n) K) * X * ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
      Matrix (Fin n) (Fin n) K)) *
    ((P : Matrix (Fin n) (Fin n) K) * Y * ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
      Matrix (Fin n) (Fin n) K)) := by
  have h : ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
      (P : Matrix (Fin n) (Fin n) K) = 1 := Units.inv_mul P
  calc _ = (P : Matrix (Fin n) (Fin n) K) * X * (((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
        Matrix (Fin n) (Fin n) K) * (P : Matrix (Fin n) (Fin n) K)) * Y *
        ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) := by
        rw [h]; simp [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem conj_one_aux {n : ℕ} {K : Type*} [Field K] (P : (Matrix (Fin n) (Fin n) K)ˣ) :
    (P : Matrix (Fin n) (Fin n) K) * 1 * ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
      Matrix (Fin n) (Fin n) K) = 1 := by
  rw [mul_one]; exact Units.mul_inv P

/-- Conjugation of `SL_n(K)` by an element of `GL_n(K)`. -/
@[expose] def conjSL {n : ℕ} {K : Type*} [Field K] (P : (Matrix (Fin n) (Fin n) K)ˣ) :
    SpecialLinearGroup (Fin n) K →* SpecialLinearGroup (Fin n) K where
  toFun g := ⟨(P : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) *
      ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K),
    by rw [det_units_conj']; exact g.2⟩
  map_one' := Subtype.ext (conj_one_aux P)
  map_mul' g h := Subtype.ext (conj_mul_aux P _ _)

theorem coe_conjSL {n : ℕ} {K : Type*} [Field K] (P : (Matrix (Fin n) (Fin n) K)ˣ)
    (g : SpecialLinearGroup (Fin n) K) :
    ((conjSL P g : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (P : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) *
      ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) := rfl

theorem comm_of_nonscalar {n : ℕ} [NeZero n] {K : Type*} [Field K] (β : Fin n → K)
    (hβ : Function.Injective β) (hβ0 : ∀ i, β i ≠ 0) (hprod : ∏ i, β i = 1)
    (A : SpecialLinearGroup (Fin n) K) (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1) :
    ∃ g h : SpecialLinearGroup (Fin n) K, (⁅g, h⁆ : SpecialLinearGroup (Fin n) K) = A := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  obtain ⟨P, L, U, hL, hU, hLd, hUd, hPA⟩ := sourour m (A : Matrix (Fin (m+1)) (Fin (m+1)) K) β
    (fun i => (β i)⁻¹) hβ0 (fun i => inv_ne_zero (hβ0 i)) (Or.inr hA)
    (by simp [mul_inv_cancel₀ (hβ0 _), A.2])
  obtain ⟨g0, h0, hc⟩ := exists_comm_of_lower_upper β hβ hβ0 hprod L U hL hU hLd hUd
  refine ⟨conjSL P g0, conjSL P h0, ?_⟩
  rw [← map_commutatorElement]
  apply Subtype.ext
  rw [coe_conjSL, hc]
  exact hPA.symm

theorem exists_torus_data (n : ℕ) (K : Type) [Field K] [Finite K] (hK : n + 1 ≤ Nat.card K)
    (hchar : n + 2 ≤ Nat.card K ∨ (-1 : K) = 1) :
    ∃ d : Fin n → Kˣ, Function.Injective d ∧ ∏ i, d i = 1 := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  rcases Nat.lt_or_ge (n + 1) (Nat.card K) with h | h
  · have hcard : n + 1 ≤ Fintype.card Kˣ := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card]; omega
    exact exists_distinct_prod_one (G := Kˣ) n hcard
  · have hcard : Nat.card K = n + 1 := le_antisymm h hK
    have hne : (-1 : K) = 1 := hchar.resolve_left (by omega)
    have hc : Fintype.card Kˣ = n := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card]; omega
    let e : Fin n ≃ Kˣ := (Fintype.equivFinOfCardEq hc).symm
    refine ⟨e, e.injective, ?_⟩
    rw [Fintype.prod_equiv e (fun i => e i) (fun x : Kˣ => x) (fun _ => rfl)]
    rw [FiniteField.prod_univ_units_id_eq_neg_one]
    exact Units.ext (by simpa using hne)

/-- Ore's conjecture for `PSL_n(K)` with `n ≥ 3` and `|K| ≥ n + 1`, via a regular diagonalisable (torus) element and the Gauss decomposition. -/
theorem ore_PSL_largeField (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n) (hK : n + 1 ≤ Nat.card K)
    [IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin n) K)] (hnc : ¬ IsMulCommutative (Matrix.ProjectiveSpecialLinearGroup (Fin n) K)) :
    commutatorSet (Matrix.ProjectiveSpecialLinearGroup (Fin n) K) = Set.univ := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fintype K := Fintype.ofFinite K
  refine Set.eq_univ_of_forall fun q => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  let π : SpecialLinearGroup (Fin n) K →* Matrix.ProjectiveSpecialLinearGroup (Fin n) K :=
    QuotientGroup.mk' _
  have hπ : ∀ x : SpecialLinearGroup (Fin n) K, (x : Matrix.ProjectiveSpecialLinearGroup (Fin n) K) = π x := fun _ => rfl
  by_cases hg : g ∈ Subgroup.center (SpecialLinearGroup (Fin n) K)
  · have : (g : Matrix.ProjectiveSpecialLinearGroup (Fin n) K) = 1 := (QuotientGroup.eq_one_iff g).2 hg
    exact mem_commutatorSet_iff.2 ⟨1, 1, by simp [this]⟩
  · by_cases hbig : n + 2 ≤ Nat.card K ∨ (-1 : K) = 1
    · have hA : ∀ c : K, (g : Matrix (Fin n) (Fin n) K) ≠ c • 1 := by
        intro c hc
        apply hg
        rw [Matrix.SpecialLinearGroup.mem_center_iff]
        refine ⟨c, ?_, ?_⟩
        · have h1 := g.2
          rw [hc, Matrix.det_smul, Matrix.det_one] at h1
          simpa using h1
        · rw [hc]; simp [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
      obtain ⟨d, hdi, hdp⟩ := exists_torus_data n K hK hbig
      obtain ⟨x, y, hxy⟩ := comm_of_nonscalar (fun i => (d i : K)) (fun a b h => hdi (Units.ext h))
        (fun i => (d i).ne_zero) (by
          have := congrArg (fun u : Kˣ => (u : K)) hdp
          simpa using this) g hA
      refine mem_commutatorSet_iff.2 ⟨π x, π y, ?_⟩
      rw [← map_commutatorElement, hxy]; rfl
    · -- remaining case: `|K| = n + 1` with `q` odd
      obtain ⟨x, y, z, hz, hxyz⟩ := thompson_SL n K hn g hg
      have hz1 : π z = 1 := (QuotientGroup.eq_one_iff z).2 hz
      refine mem_commutatorSet_iff.2 ⟨π x, π y, ?_⟩
      have : π g = ⁅π x, π y⁆ * π z := by
        rw [hxyz, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]; rfl
      rw [hπ g, this, hz1, mul_one]

end CFSG.LeanEval.Ore
