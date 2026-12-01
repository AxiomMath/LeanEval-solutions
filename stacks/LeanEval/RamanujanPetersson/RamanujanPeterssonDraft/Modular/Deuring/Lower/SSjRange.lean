module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.SS3Exist
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.SSj
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Supersingular.Basic
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular

set_option maxSynthPendingDepth 3

/-!
# Supersingular `j`-invariants lie in `F_{p²} ⊆ F_q` (node L-SS3)
-/

@[expose] public section

namespace RamanujanPetersson.SS3

open Polynomial

/-- A supersingular `j` (Hasse invariant `0`) is algebraic over `F_p`. -/
theorem ssJ_isAlgebraic (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (K : Type*) [Field K]
    [IsAlgClosed K] [CharP K p] [DecidableEq K] [Algebra (ZMod p) K] (j : K)
    (hj : j ∈ RamanujanPetersson.supersingularJ p K) : IsAlgebraic (ZMod p) j := by
  rw [RamanujanPetersson.supersingularJ_eq_image_legendreJ p hp2 K] at hj
  obtain ⟨l, hl, rfl⟩ := hj
  have hl' : l ∈ (((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)).roots.toFinset) := hl
  rw [Multiset.mem_toFinset] at hl'
  have hne : ((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)) ≠ 0 := by
    intro h0
    have := RamanujanPetersson.deuringPolynomial_map_eval_zero (K := K) ((p - 1) / 2)
    rw [h0] at this; simp at this
  have hroot := (Polynomial.mem_roots hne).1 hl'
  have hal : IsAlgebraic (ZMod p) l := by
    refine ⟨(RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom (ZMod p)), ?_, ?_⟩
    · intro h0
      have := RamanujanPetersson.deuringPolynomial_map_eval_zero (K := ZMod p) ((p - 1) / 2)
      rw [h0] at this; simp at this
    · have e : (Int.castRingHom K) = (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)) :=
        RingHom.ext_int _ _
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map, ← e]
      exact (Polynomial.IsRoot.def.1 hroot)
  unfold RamanujanPetersson.legendreJ
  let A := algebraicClosure (ZMod p) K
  have hlA : l ∈ A := (mem_algebraicClosure_iff).2 hal
  have : (2 : K) ^ 8 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) ∈ A := by
    refine div_mem (mul_mem (pow_mem (by
      have : (2 : K) = ((2 : ℕ) : K) := by norm_cast
      rw [this]; exact natCast_mem A 2) 8) (pow_mem (add_mem (sub_mem (pow_mem hlA 2) hlA)
        (one_mem A)) 3)) (mul_mem (pow_mem hlA 2) (pow_mem (sub_mem hlA (one_mem A)) 2))
  exact (mem_algebraicClosure_iff).1 this

/-- **(C, first half)** A supersingular `j` satisfies `j^{p²} = j`. -/
theorem ssJ_pow (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (K : Type*) [Field K]
    [IsAlgClosed K] [CharP K p] [DecidableEq K] [Algebra (ZMod p) K] (j : K)
    (hj : j ∈ RamanujanPetersson.supersingularJ p K) : j ^ (p ^ 2) = j := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hal := ssJ_isAlgebraic p hp2 K j hj
  let L := IntermediateField.adjoin (ZMod p) ({j} : Set K)
  haveI : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hal.isIntegral
  haveI : Finite L := Module.finite_of_finite (ZMod p)
  letI : Fintype L := Fintype.ofFinite L
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  obtain ⟨m, -, hm⟩ := FiniteField.card L p
  have hm1 : 1 ≤ (m : ℕ) := m.pos
  have h2 : (2 : L) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : L) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff L p 2).1 h20))
  have h3 : (3 : L) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : L) = 0 := by exact_mod_cast h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1
      ((CharP.cast_eq_zero_iff L p 3).1 h30))
  let jL : L := ⟨j, IntermediateField.mem_adjoin_simple_self (ZMod p) j⟩
  obtain ⟨⟨a, b⟩, hab, hj0⟩ := exists_model_of_j h2 h3 jL
  simp only at hab hj0
  have hjK : jShort (algebraMap L K a) (algebraMap L K b) = j := by
    rw [← jShort_map, hj0]; rfl
  have hdvd := dvd_trace_of_jShort_mem p m hm hm1 hp2 a b hab K (hjK ▸ hj)
  haveI hell : (shortW a b).IsElliptic := shortW_isElliptic h2 a b hab
  haveI : ExpChar L p := ExpChar.prime hp.out
  have hss : (shortW a b).IsSupersingular p := by
    rw [WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hdvd
  have := ss_j_pow p hp.out (shortW a b) hss
  rw [shortW_j, hj0] at this
  have := congrArg (algebraMap L K) this
  simpa using this

/-- **(C)** Supersingular `j`-invariants lie in `F_{p²} ⊆ F_q` (`n` even). -/
theorem ssJ_mem_range {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hcard : Fintype.card F = p ^ n)
    (hn : Even n) (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] [CharP K p] [DecidableEq K]
    [Algebra (ZMod p) K] (j : K) (hj : j ∈ RamanujanPetersson.supersingularJ p K) :
    j ∈ Set.range (algebraMap F K) := by
  have h := ssJ_pow p hp5 K j hj
  obtain ⟨k, hk⟩ := hn
  have key : ∀ i : ℕ, j ^ (p ^ 2) ^ i = j := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, h]
  apply mem_range_algebraMap_of_pow_card
  rw [hcard, hk, ← two_mul, pow_mul]
  exact key k

end RamanujanPetersson.SS3
