module

public import LeanEval.Ore.Lie.GLCore.XChoice
public import LeanEval.Ore.Lie.GLCore.StepAux

/-!
# The φ-peel step

`A = fromBlocks 1 A12 A21 (S + A21 * A12)` on `Fin d ⊕ ι` (`d = deg φ`), i.e. the compression of `A` to
the first block is `1` and the Schur complement is `S`.  If `S = B' * E'` (`B'`, `E'⁻¹` cyclic of charpoly
`f'`) then, for any `X` with charpoly `φ`,
`B = fromBlocks X 0 (A21 * X) B'`, `E = fromBlocks X⁻¹ (X⁻¹ * A12) 0 E'` satisfy `A = B * E`,
`E⁻¹ = fromBlocks X (-(A12 * E'⁻¹)) 0 E'⁻¹`.
* coprime case (`IsCoprime φ f'`): any `X` works (`isCyc_lower_of_coprime`).
* `φ ∣ f'`: apply the induction hypothesis to `S` with `c = A21 *ᵥ w ≠ 0`, `r = ξ ᵥ* A12 ≠ 0`
  and choose `X` by `exists_good_X`.
Side conditions: `range φ(B) ⊆ 0 ⊕ ι` (first block row of `φ(B)` is `φ(X) = 0`), so `c0 ∉ range φ(B)`
once `c0 ∘ inl ≠ 0`; `ker φ(E⁻¹) ⊇ Fin d ⊕ 0`, so `r0` is nonzero there once `r0 ∘ inl ≠ 0`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem phiFact_step_coprime {φ f' : K[X]} (hφ : Irreducible φ) (hm : φ.Monic) (h0 : φ.coeff 0 ≠ 0)
    (hcop : IsCoprime φ f')
    (A12 : Matrix (Fin φ.natDegree) ι K) (A21 : Matrix ι (Fin φ.natDegree) K) (S : Matrix ι ι K)
    (hS : CycFact f' S) (c0 r0 : Fin φ.natDegree ⊕ ι → K)
    (hc0 : (fun i => c0 (Sum.inl i)) ≠ 0) (hr0 : (fun i => r0 (Sum.inl i)) ≠ 0) :
    PhiFact φ (φ * f') (fromBlocks 1 A12 A21 (S + A21 * A12)) c0 r0 := by
  obtain ⟨B', E', hE', rfl, hB', hE''⟩ := hS
  obtain ⟨X, hX⟩ := exists_matrix_charpoly hm
  exact phiFact_of_blocks h0 X hX A12 A21 B' E' hE'
    (isCyc_lower_of_coprime hφ hcop X hX B' hB' (A21 * X))
    (isCyc_upper_of_coprime hφ hcop X hX E'⁻¹ hE'' (-(A12 * E'⁻¹))) c0 r0 hc0 hr0

theorem phiFact_step_dvd [Finite K] {φ f' : K[X]} (hφ : Irreducible φ) (hm : φ.Monic)
    (h0 : φ.coeff 0 ≠ 0) (hqd : ¬ (Nat.card K = 2 ∧ φ.natDegree = 2)) (hdvd : φ ∣ f')
    (A12 : Matrix (Fin φ.natDegree) ι K) (A21 : Matrix ι (Fin φ.natDegree) K) (S : Matrix ι ι K)
    (hA12 : A12 ≠ 0) (hA21 : A21 ≠ 0)
    (hS : ∀ c r : ι → K, c ≠ 0 → r ≠ 0 → PhiFact φ f' S c r) (c0 r0 : Fin φ.natDegree ⊕ ι → K)
    (hc0 : (fun i => c0 (Sum.inl i)) ≠ 0) (hr0 : (fun i => r0 (Sum.inl i)) ≠ 0) :
    PhiFact φ (φ * f') (fromBlocks 1 A12 A21 (S + A21 * A12)) c0 r0 := by
  obtain ⟨h, rfl⟩ := hdvd
  -- a column `w` with `A21 w ≠ 0` and a row functional `ξ` with `ξ A12 ≠ 0`
  obtain ⟨w, hw⟩ : ∃ w, A21 *ᵥ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hA21
    ext i j
    simpa [Matrix.mulVec_single_one] using congrFun (hcon (Pi.single j 1)) i
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ ᵥ* A12 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hA12
    ext j k
    simpa [Matrix.single_one_vecMul] using congrFun (hcon (Pi.single j 1)) k
  obtain ⟨B', E', hE', hSe, hB', hE'', hc, v, hv, hr⟩ := hS (A21 *ᵥ w) (ξ ᵥ* A12) hw hξ
  obtain ⟨X, hX, hll, hur⟩ := exists_good_X hφ hm h0 hqd B' E'⁻¹ hB' hE'' A21 A12 ⟨w, hc⟩ ⟨ξ, v, hv, hr⟩
  subst hSe
  exact phiFact_of_blocks h0 X hX A12 A21 B' E' hE'
    (isCyc_lower_of_llBlock hφ (dvd_mul_right φ h) X hX B' hB' (A21 * X) hll)
    (isCyc_upper_of_urBlock hφ (dvd_mul_right φ h) X hX E'⁻¹ hE'' (-(A12 * E'⁻¹)) hur) c0 r0 hc0 hr0

end CFSG.LeanEval.Ore.GLCore
