module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DeligneConjectureConclusions
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Deligne's conclusions for finite-image rank-one representations (BLUEPRINT-CS.md, node K3)

If `ρ : G →* GL₁(K)` is continuous and takes values in the `n`-th roots of unity, then
`HasDeligneConclusions Fr p ι ρ` holds for every family `Fr` of Frobenius elements, every `p`
and every embedding `ι : K →+* ℂ`.  The number field is `E = ℚ(μ_n) ⊆ K`, the Frobenius
characteristic polynomials are `X - ρ(Fr x)`, and the companion at `v` is the same character read
in `E_v ⊇ E`.  Continuity of the companion comes from the discreteness of the finite set `μ_n ⊆ K`.
-/

@[expose] public section

open Polynomial NumberField IsDedekindDomain Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum

/-- The characteristic polynomial of a `1 × 1` matrix is `X - a`. -/
theorem charpoly_fin_one {R : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) :
    A.charpoly = X - C (A 0 0) := by
  simp [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]

section

variable {G P K : Type*} [Group G] [TopologicalSpace G] [Field K] [CharZero K]
  [TopologicalSpace K] [T1Space K]

/-- **Deligne's conclusions for finite-image rank-one representations.**  A continuous
`ρ : G →* GL₁(K)` with `ρ(g)ⁿ = 1` for all `g` (`n > 0`) satisfies `HasDeligneConclusions`. -/
theorem hasDeligneConclusions_of_pow_eq_one (Fr : P → G) (p : ℕ) (ι : K →+* ℂ) (n : ℕ)
    (hn : 0 < n) (ρ : G →* GL (Fin 1) K) (hρ : Continuous ρ)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) 0 0 ^ n = 1) :
    HasDeligneConclusions Fr p ι ρ := by
  classical
  set a : G → K := fun g => ((ρ g : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) 0 0 with ha
  have ha_mul : ∀ g h, a (g * h) = a g * a h := by
    intro g h
    simp [ha, Matrix.mul_apply]
  have ha_one : a 1 = 1 := by simp [ha]
  have hS : {x : K | x ^ n = 1}.Finite := by
    refine (Polynomial.nthRoots n (1 : K)).toFinset.finite_toSet.subset fun x hx => ?_
    simpa [Polynomial.mem_nthRoots hn] using hx
  have : Finite {x : K | x ^ n = 1} := hS.to_subtype
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ {x : K | x ^ n = 1}
  have hint : ∀ x ∈ {x : K | x ^ n = 1}, IsIntegral ℚ x := by
    intro x hx
    refine IsIntegral.of_pow hn ?_
    rw [show x ^ n = 1 from hx]
    exact isIntegral_one
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin hint
  have haE : ∀ g, a g ∈ E := fun g => IntermediateField.subset_adjoin ℚ _ (hpow g)
  have hcharpoly : ∀ g, ((ρ g : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K).charpoly =
      X - C (a g) := fun g => charpoly_fin_one _
  let f : G →* E :=
    { toFun := fun g => ⟨a g, haE g⟩
      map_one' := Subtype.ext ha_one
      map_mul' := fun g h => Subtype.ext (ha_mul g h) }
  have : NumberField E := ⟨⟩
  refine ⟨⟨E, inferInstance, fun x n => ?_⟩, ?_, ⟨E, inferInstance, fun x => X - C
    (f (Fr x)), ?_, ?_⟩⟩
  · rw [hcharpoly]
    rcases n with _ | _ | n
    · simpa [coeff_X, coeff_C] using E.neg_mem (haE (Fr x))
    · simp [coeff_X]
    · simp [coeff_X]
  · intro x z hz
    rw [hcharpoly] at hz
    have h1 : (ι (a (Fr x))) = z := by
      simp [Polynomial.map_sub] at hz
      linear_combination -hz
    have hun : (ι (a (Fr x))) ^ n = 1 := by rw [← map_pow, hpow, map_one]
    rw [← h1]
    exact (Complex.norm_eq_one_of_pow_eq_one hun hn.ne')
  · intro x
    rw [hcharpoly]
    simp [f]
  · intro v _
    let χ : G →* Eˣ := f.toHomUnits
    let ρv : G →* GL (Fin 1) (v.adicCompletion E) :=
      (Units.map (Matrix.scalar (Fin 1) : v.adicCompletion E →+* _).toMonoidHom).comp
        ((Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom).comp χ)
    refine ⟨ρv, ?_, fun x => ?_⟩
    · let D := {x : K // x ^ n = 1}
      have : Finite D := hS.to_subtype
      have : DiscreteTopology D := Finite.instDiscreteTopology
      let ψ : G → D := fun g => ⟨a g, hpow g⟩
      have hψ : Continuous ψ := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_apply 0).comp ((continuous_apply 0).comp
          ((Units.continuous_val (M := Matrix (Fin 1) (Fin 1) K)).comp hρ))
      have hfac : ∀ g h, ψ g = ψ h → ρv g = ρv h := by
        intro g h hgh
        have h' : a g = a h := congrArg Subtype.val hgh
        have : f g = f h := Subtype.ext h'
        have hχ : χ g = χ h := Units.ext this
        simp only [ρv, MonoidHom.comp_apply, hχ]
      rw [continuous_def]
      intro s _
      have : ρv ⁻¹' s = ψ ⁻¹' (ψ '' (ρv ⁻¹' s)) := by
        refine Set.Subset.antisymm (Set.subset_preimage_image ψ _) ?_
        rintro g ⟨h, hh, hgh⟩
        change ρv g ∈ s
        rw [← hfac h g hgh]; exact hh
      rw [this]
      exact (isOpen_discrete _).preimage hψ
    · rw [charpoly_fin_one]
      simp [ρv, χ]

end

end DirichletWeylBound.CharSum
