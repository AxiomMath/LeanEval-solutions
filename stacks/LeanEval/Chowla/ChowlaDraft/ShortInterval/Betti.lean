import Mathlib
import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormPolynomial
import LeanEval.Chowla.ChowlaDraft.ShortInterval.IntervalCohomology
import LeanEval.Chowla.ChowlaDraft.Etale.AffinePoints
import LeanEval.Chowla.ChowlaDraft.Etale.AffineCompactification
import LeanEval.Chowla.ChowlaDraft.Etale.DeligneQuadratic
import LeanEval.Chowla.ChowlaDraft.Etale.PadicComplexEmbedding
import LeanEval.Chowla.ChowlaDraft.Etale.SumBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Betti-number input for Sawin–Shusterman, Theorem 2.1

This file isolates the remaining geometric input of the proof of Theorem 2.1 of
W. Sawin and M. Shusterman, *On the Chowla and twin primes conjectures over `𝔽_q[T]`*, §2:
for a primitive quadratic character modulo a squarefree monic `E` of degree `m`, the compactly supported
cohomology of `X = {h ∈ 𝔸ᵗ : G_E(h) ≠ 0}` with coefficients in the quadratic character sheaf of `G_E` vanishes
outside degrees `t`, `t + 1` and has dimension `≤ 2 binom(m - 1, t)` there.
The Grothendieck–Lefschetz trace formula and Deligne's Weil II bound turn this into a bound for the character sum.

* `weighted_betti_le`: the (sorry-free) derivation of the weak form from the strong form.
* `exists_betti_bound`: the geometric statement (from N1 `finrank_intervalCohomology_le` and SumBound; to be refined to a statement about
  `finrank H^i_c(X, representationSheaf ρ)` once the sheaf `ρ`, the point identification
  and the trace bound are integrated).
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped Classical

/-- **Weak form from the strong form**: Betti numbers vanishing outside `{t, t+1}` and bounded by `c` there give
`∑ᵢ βᵢ q^{i/2} ≤ (√q + 1) c q^{t/2}`. -/
theorem weighted_betti_le {q : ℝ} (hq : 0 ≤ q) {t c : ℕ} (β : ℤ → ℕ)
    (hβ : ∀ i, β i ≤ if i = t then c else if i = (t : ℤ) + 1 then c else 0) :
    ∑ᶠ i : ℤ, (β i : ℝ) * q ^ ((i : ℝ) / 2) ≤ (Real.sqrt q + 1) * c * q ^ ((t : ℝ) / 2) := by
  have hsupp : Function.support (fun i : ℤ => (β i : ℝ) * q ^ ((i : ℝ) / 2)) ⊆
      ↑({(t : ℤ), (t : ℤ) + 1} : Finset ℤ) := by
    intro i hi
    by_contra hmem
    apply hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hmem
    have := hβ i
    rw [if_neg hmem.1, if_neg hmem.2] at this
    simp [Nat.le_zero.mp this]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by omega)]
  have h1 : (β t : ℝ) * q ^ (((t : ℤ) : ℝ) / 2) ≤ c * q ^ ((t : ℝ) / 2) := by
    have := hβ t
    rw [if_pos rfl] at this
    push_cast
    gcongr
  have h2 : (β ((t : ℤ) + 1) : ℝ) * q ^ ((((t : ℤ) + 1 : ℤ) : ℝ) / 2) ≤
      c * (Real.sqrt q * q ^ ((t : ℝ) / 2)) := by
    have := hβ ((t : ℤ) + 1)
    rw [if_neg (by omega), if_pos rfl] at this
    have e : q ^ ((((t : ℤ) + 1 : ℤ) : ℝ) / 2) = Real.sqrt q * q ^ ((t : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hq (by positivity)]
      congr 1
      push_cast
      ring
    rw [e]
    gcongr
  calc _ ≤ c * q ^ ((t : ℝ) / 2) + c * (Real.sqrt q * q ^ ((t : ℝ) / 2)) := add_le_add h1 h2
    _ = _ := by ring

universe u

open AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier

/-- The quadratic character is invariant under ring isomorphisms of finite fields. -/
theorem quadraticChar_ringEquiv {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L]
    [Fintype L] [DecidableEq L] (e : K ≃+* L) (x : K) :
    quadraticChar K x = quadraticChar L (e x) := by
  by_cases h0 : x = 0
  · simp [h0]
  · have h0' : e x ≠ 0 := by simpa using h0
    rw [quadraticChar_apply, quadraticChar_apply, quadraticCharFun, quadraticCharFun]
    have : IsSquare (e x) ↔ IsSquare x := by
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨e.symm r, by apply e.injective; simpa using hr⟩
      · rintro ⟨r, hr⟩
        exact ⟨e r, by rw [hr, map_mul]⟩
    simp [h0, h0', this]

/-- **Geometric input of Sawin–Shusterman, Theorem 2.1** (the cohomological bound, in character-sum form),
for a primitive quadratic character, i.e. for `quadraticChar ∘ N_{F[X]/(E)/F}` (see `NormCharacter.lean`).
Let `E` be monic squarefree of degree `m ≥ 1`, `a : F[X]`, `t ≤ m`, and `G = intervalNormPoly E a t`, so that
`G(v) = N(a + ∑ v_i X^i)`. Then there are natural numbers `βᵢ` (the dimensions of `H^i_c(X_{k̄}, L)`, for
`X = {G ≠ 0} ⊆ 𝔸ᵗ` and `L` the quadratic character sheaf of `G`), zero for `i ∉ {t, t+1}` and
`≤ 2 binom(m - 1, t)` for `i ∈ {t, t+1}`, such that the character sum over `𝔽_q` is bounded by `∑ βᵢ q^{i/2}`.
See BLUEPRINT-SS21.md, node N1 (`h^t ≤ binom(m-1,t) + r`, `h^{t+1} ≤ 2r`, `r ≤ binom(m-1,t)`). -/
theorem exists_betti_bound {F : Type u} [Field F] [Fintype F] (hF : ringChar F ≠ 2) {E : F[X]}
    (hE : E.Monic) (hs : Squarefree E) (hE1 : 0 < E.natDegree) (a : F[X]) (t : ℕ)
    (ht : t ≤ E.natDegree) :
    ∃ β : ℤ → ℕ,
      (∀ i, β i ≤ if i = t then 2 * (E.natDegree - 1).choose t
        else if i = (t : ℤ) + 1 then 2 * (E.natDegree - 1).choose t else 0) ∧
      ‖((∑ v : Fin t → F, quadraticChar F (MvPolynomial.eval v (intervalNormPoly E a t)) : ℤ) : ℝ)‖ ≤
        ∑ᶠ i : ℤ, (β i : ℝ) * (Fintype.card F : ℝ) ^ ((i : ℝ) / 2) := by
  classical
  by_cases hG0 : intervalNormPoly E a t = 0
  · refine ⟨fun _ => 0, fun i => by simp only [Nat.zero_le], ?_⟩
    simp [hG0]
  haveI := ChowlaDraft.PrincipalOpenRing.connectedSpace hG0
  set G := intervalNormPoly E a t with hGdef
  set A := ChowlaDraft.PrincipalOpenRing F t G with hAdef
  haveI h2 : IsUnit (2 : A) := ChowlaDraft.QuadraticCover.isUnit_two_of_ringChar hF
  haveI hGu : IsUnit (algebraMap (MvPolynomial (Fin t) F) A G) :=
    IsLocalization.Away.algebraMap_isUnit _
  let B := AlgebraicGeometry.BigEtaleSite.containing (Spec (.of A))
  have hX : B.Contains (Spec (.of A)) := AlgebraicGeometry.BigEtaleSite.contains_containing _
  let X : B.Scheme := B.obj _ hX
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  obtain ⟨n, hn⟩ := FiniteField.card F (ringChar F)
  obtain ⟨ℓ, hℓle, hℓ⟩ := Nat.exists_infinite_primes (ringChar F + 1)
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓp : ℓ ≠ ringChar F := by omega
  let kbar := AlgebraicClosure F
  have hconn : ConnectedSpace (Spec (.of A)) := ChowlaDraft.PrincipalOpenRing.connectedSpace hG0
  obtain ⟨y0⟩ : Nonempty (Spec (.of A)) := hconn.toNonempty
  let x : AlgebraicGeometry.GeometricPoint (Spec (.of A)) := Stacks.Frobenius.geometricPointAt _ y0
  let j := ChowlaDraft.principalOpenCompactification F t G
  obtain ⟨ι⟩ := ChowlaDraft.nonempty_padic_ringHom_complex ℓ
  let ρ := ChowlaDraft.QuadraticCover.quadraticCoverCharacter h2 hGu x ℓ
  have hρ : Continuous ρ := ChowlaDraft.QuadraticCover.continuous_quadraticCoverCharacter h2 hGu x ℓ
  have hD : ∀ ι : ℚ_[ℓ] →+* ℂ, Stacks.EtaleCohomology.HasDeligneConclusions
      (Stacks.EtaleCohomology.geometricFrobeniusFamily (ChowlaDraft.specStructureMap F A) x)
      (ringChar F) ι ρ := fun ι =>
    ChowlaDraft.hasDeligneConclusions_of_continuous_of_sq_eq_one _ _ ρ hρ
      (ChowlaDraft.QuadraticCover.quadraticCoverCharacter_sq h2 hGu x ℓ) ι
  have hE2 := ChowlaDraft.norm_sum_frobenius_le_sum_finrank B ℓ kbar (ringChar F) n hn.2 hℓp X
    (ChowlaDraft.specStructureMap F A) j x ρ hρ hD ι
  have hterm : ∀ v : {v : Fin t → F // MvPolynomial.eval v G ≠ 0},
      ((ρ (Stacks.EtaleCohomology.geometricFrobeniusFamily (ChowlaDraft.specStructureMap F A) x
        (ChowlaDraft.pointOf G v)) : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 =
        ((quadraticChar F (MvPolynomial.eval v.1 G) : ℤ) : ℚ_[ℓ]) := by
    intro v
    haveI : Finite ((Spec (CommRingCat.of A)).residueField (ChowlaDraft.pointOf G v).1) :=
      finite_residueField (ChowlaDraft.specStructureMap F A) _ (ChowlaDraft.pointOf G v).2
    letI := Fintype.ofFinite ((Spec (CommRingCat.of A)).residueField (ChowlaDraft.pointOf G v).1)
    have h := ChowlaDraft.QuadraticCover.quadraticCoverCharacter_geometricFrobeniusFamily h2 hGu x ℓ
      (ChowlaDraft.specStructureMap F A) (ChowlaDraft.pointOf G v)
    have h' := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℚ_[ℓ] => M 0 0) h
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h'
    refine h'.trans ?_
    letI := residueAlgebra F A (ChowlaDraft.pointOf G v).1
    have key : quadraticChar _ (residueRingHom A (ChowlaDraft.pointOf G v).1
        (algebraMap (MvPolynomial (Fin t) F) A G)) = quadraticChar F (MvPolynomial.eval v.1 G) := by
      rw [quadraticChar_ringEquiv (ChowlaDraft.residueEquivOf G v).toRingEquiv]
      congr 1
      exact ChowlaDraft.residueEquivOf_residueRingHom_algebraMap G v G
    rw [key]
  have hsum : ‖ι (∑ᶠ (y : closedPoints (Spec (CommRingCat.of A)))
        (_ : residueDegree (ChowlaDraft.specStructureMap F A) y.1 = 1),
        ((ρ (Stacks.EtaleCohomology.geometricFrobeniusFamily (ChowlaDraft.specStructureMap F A) x y) :
          GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0)‖ =
      ‖((∑ v : Fin t → F, quadraticChar F (MvPolynomial.eval v G) : ℤ) : ℝ)‖ := by
    refine (congrArg (fun z => ‖ι z‖) (ChowlaDraft.finsum_closedPoints_degOne_eq_sum G
      (fun y => ((ρ (Stacks.EtaleCohomology.geometricFrobeniusFamily
        (ChowlaDraft.specStructureMap F A) x y) : GL (Fin 1) ℚ_[ℓ]) :
          Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0))).trans ?_
    simp_rw [hterm]
    have hsub : ∑ v : {v : Fin t → F // MvPolynomial.eval v G ≠ 0},
        quadraticChar F (MvPolynomial.eval v.1 G) =
        ∑ v : Fin t → F, quadraticChar F (MvPolynomial.eval v G) := by
      refine (Finset.sum_subtype (Finset.univ.filter (fun v => MvPolynomial.eval v G ≠ 0))
        (p := fun v => MvPolynomial.eval v G ≠ 0) (by simp)
        (fun v => quadraticChar F (MvPolynomial.eval v G))).symm.trans ?_
      exact Finset.sum_filter_of_ne (fun v _ h hv => h (by simp [hv]))
    rw [← hsub]
    simp only [map_sum, map_intCast]
    rw [← Int.cast_sum, Complex.norm_intCast, Real.norm_eq_abs]
  refine ⟨fun i => Module.finrank ℚ_[ℓ] (Stacks.EtaleCohomology.LAdicSheaf.rationalGeometricCompactlySupportedCohomology
    B X ℓ (ChowlaDraft.specStructureMap F A) j kbar
    (Stacks.EtaleCohomology.LAdicSheaf.representationSheaf B X x ρ hρ) i), fun i => ?_, ?_⟩
  · exact finrank_intervalCohomology_le hF hE hs hE1 a t ht hG0 B ℓ hℓp
      (by have := (Fact.out : (ringChar F).Prime).two_le; omega) kbar hX x j i
  · refine (le_of_eq hsum.symm).trans ?_
    have hc : (Fintype.card F : ℝ) = (((ringChar F) ^ (n : ℕ) : ℕ) : ℝ) := by rw [hn.2]
    rw [hc]
    exact hE2

end ChowlaAndTwinPrimeOverFqT
