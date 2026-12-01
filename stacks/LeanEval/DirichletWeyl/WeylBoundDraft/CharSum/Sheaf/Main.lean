module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Vanishing
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Transport
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.ProductRep
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.AdicPrime

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-SHEAF: assembly of the sheaf-theoretic inputs

* `exists_traceData`: for every tuple `cs` of characters, a continuous finite-image rank-one `ρ_cs`
  (S1) with `ι (Σ_{i ∈ [0,4]} (-1)^i Tr(F_i^n | H^i_c)) = kummerSum cs n` for all `n ≥ 1` (S2, S4);
* `exists_frobeniusData_of_liftedSum`: the node `exists_frobeniusData` (S1–S5), given the elementary
  identification `liftedSum = kummerSum (pyTuple χ ψ)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.Sheaf

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- **Trace data for the Kummer sheaf of `cs`** (S1, S2, S4): the cohomology of `ℱ_{ρ_cs}` on `X'`
computes the Kummer sums `kummerSum cs n` for all `n ≥ 1` as alternating traces of `F^n`. -/
theorem exists_traceData (hp : p ≠ 2) (cs : Fin 5 → MulChar (ZMod p) ℂ) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : ℓ ≠ p) (ι : ℚ_[ℓ] →+* ℂ)
      (ρ : EtaleFundamentalGroup (arrangementScheme (ZMod p)) (xBase p) →* GL (Fin 1) ℚ_[ℓ])
      (hρ : Continuous ρ),
      p - 1 ∣ ℓ - 1 ∧
      (∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1) ∧
      (∀ y : closedPoints (arrangementScheme (ZMod p)),
        ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
          GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) = frobValue cs y) ∧
      ∀ n : ℕ, 1 ≤ n →
        ι (∑ i ∈ Finset.Icc (0 : ℤ) 4, (-1 : ℚ_[ℓ]) ^ i *
          LinearMap.trace ℚ_[ℓ] (cohH ℓ ρ hρ i)
            (((frobEquiv i : cohH ℓ ρ hρ i ≃ₗ[ℚ_[ℓ]] cohH ℓ ρ hρ i) :
              cohH ℓ ρ hρ i →ₗ[ℚ_[ℓ]] cohH ℓ ρ hρ i) ^ n)) = Assembly.kummerSum cs n := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨ℓ, hℓprime, hlt, hmod⟩ := exists_aux_prime p hp2
  haveI : Fact ℓ.Prime := ⟨hℓprime⟩
  have hdiv : p - 1 ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓprime.one_le).1 hmod.symm
  have hℓ : ℓ ≠ p := hlt.ne'
  obtain ι := (nonempty_padic_ringHom_complex (ℓ := ℓ)).some
  obtain ⟨ρ, hρ, hpow, hFrob⟩ := exists_kummerRep ℓ ι hdiv cs
  refine ⟨ℓ, inferInstance, hℓ, ι, ρ, hρ, hdiv, hpow, hFrob, fun n hn => ?_⟩
  have h1 := traceFormula_closed ℓ hℓ ρ hρ n hn
  simp_rw [trace_pow_fin_one] at h1
  have h2 := pointSum_eq_kummerSum ℓ ι cs
    (fun y => ((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
      GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) hFrob n hn
  rw [h1] at h2
  rw [← h2]
  congr 1
  rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (0 : ℤ) 4)]
  · refine (Finset.sum_congr rfl fun i _ => ?_).symm
    rcases Int.even_or_odd i with he | ho
    · simp [he.neg_one_zpow, he]; rfl
    · simp [ho.neg_one_zpow, Int.not_even_iff_odd.2 ho]; rfl
  · intro i hi
    by_contra hmem
    have hsub := subsingleton_cohH_of_notMem (ρ := ρ) (hρ := hρ) hℓ i (by simpa using hmem)
    apply hi
    have : ((frobH ℓ ρ hρ i).hom ^ n) = 0 := Subsingleton.elim _ _
    simp [this]

/-- **The node `exists_frobeniusData`** (S1–S5), given `liftedSum χ ψ = kummerSum (pyTuple χ ψ)`. -/
theorem exists_frobeniusData_of_liftedSum (hp : p ≠ 2) (χ ψ : MulChar (ZMod p) ℂ)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (hlift : ∀ n : ℕ, Assembly.liftedSum χ ψ n = Assembly.kummerSum (Assembly.pyTuple χ ψ) n) :
    Nonempty (Assembly.FrobeniusData p χ ψ) := by
  obtain ⟨ℓ, _, hℓ, ι, ρ, hρ, hdiv, hpow, hFrob, htr⟩ := exists_traceData hp (Assembly.pyTuple χ ψ)
  haveI : ∀ i, FiniteDimensional ℚ_[ℓ] (cohH ℓ ρ hρ i) := fun i => finiteDim_cohH hℓ i
  refine Assembly.nonempty_frobeniusData_of_universe (W := fun i => (cohH ℓ ρ hρ i : Type 1)) ι
    (Finset.Icc (0 : ℤ) 4) (fun i => frobEquiv i) (fun n hn => ?_) (fun i _ z hz => ?_)
    (fun i _ hi => ?_)
  · rw [hlift n]; exact htr n hn
  · exact norm_le_of_isRoot_charpoly hℓ hpow ι i z hz
  · have := kummer_vanishing hp χ ψ hχ hψ ℓ hℓ ι ρ hρ hdiv hpow hFrob i hi
    exact Module.finrank_zero_of_subsingleton

end DirichletWeylBound.CharSum.Sheaf
