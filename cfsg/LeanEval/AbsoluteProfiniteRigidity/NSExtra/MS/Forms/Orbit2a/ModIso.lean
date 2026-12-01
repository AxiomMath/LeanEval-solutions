module

public import Mathlib

/-!
# O2a: modules over a reduced Artinian commutative ring

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (the isotypic decomposition `V = ⊕ V[𝔪]` of
`V` under the centre `Z = ∏ F_i`; Skolem–Noether type classification used in `Orbit2a/Conj.lean`).

A module `M` over a reduced Artinian commutative ring `R` is the internal direct sum of the
`𝔪`-torsion submodules `M[𝔪]` over the maximal ideals (`isInternal_tors`, Chinese remainder
theorem), and two such modules (finite over a field `K`) are isomorphic as soon as all `M[𝔪]` have
the same `K`-dimension (`linearEquivOfFinrank_tors`).  If `R` acts faithfully, every `M[𝔪]` is
nonzero (`tors_ne_bot`).

## References

* Standard commutative algebra (Atiyah–Macdonald, Ch. 8: Artinian rings are finite products of
  Artinian local rings; reduced ones are products of fields).
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Submodule

section

variable (R M : Type*) [CommRing R] [IsArtinianRing R] [IsReduced R] [AddCommGroup M] [Module R M]

/-- The torsion submodule at a maximal ideal. -/
abbrev tors (𝔪 : MaximalSpectrum R) : Submodule R M := torsionBySet R M 𝔪.asIdeal

/-- General fact: a module over a reduced Artinian commutative ring is the internal direct sum of its
torsion submodules `M[𝔪]` at the maximal ideals. -/
theorem isInternal_tors [DecidableEq (MaximalSpectrum R)] :
    DirectSum.IsInternal fun 𝔪 : MaximalSpectrum R => tors R M 𝔪 := by
  classical
  have := Fintype.ofFinite (MaximalSpectrum R)
  have hp : ((Finset.univ : Finset (MaximalSpectrum R)) : Set (MaximalSpectrum R)).Pairwise
      fun i j => i.asIdeal ⊔ j.asIdeal = ⊤ := fun i _ j _ h => by
    exact (MaximalSpectrum.isCoprime_of_ne h).sup_eq
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · exact (supIndep_torsionBySet_ideal hp).iSupIndep_of_univ
  · have h := iSup_torsionBySet_ideal_eq_torsionBySet_iInf (R := R) (M := M) hp
    simp only [Finset.mem_univ, iSup_pos, iInf_pos] at h
    rw [h, ← IsArtinianRing.nilradical_eq_iInf]
    rw [nilradical_eq_zero]
    refine eq_top_iff.2 fun x _ => ?_
    rw [mem_torsionBySet_iff]
    rintro ⟨a, ha⟩
    have : a = 0 := by simpa using ha
    simp [this]

/-- The residue field at a maximal ideal. -/
noncomputable abbrev resField (𝔪 : MaximalSpectrum R) : Type _ := R ⧸ 𝔪.asIdeal

/-- The residue field `R ⧸ 𝔪` is a field. -/
noncomputable instance (𝔪 : MaximalSpectrum R) : Field (resField R 𝔪) :=
  haveI := 𝔪.isMaximal
  Ideal.Quotient.field 𝔪.asIdeal

/-- An `R`-linear equivalence `M ≃ N` from `R`-linear equivalences of all the `𝔪`-torsion parts. -/
noncomputable def linearEquivOfTors {N : Type*} [AddCommGroup N] [Module R N]
    (e : ∀ 𝔪 : MaximalSpectrum R, tors R M 𝔪 ≃ₗ[R] tors R N 𝔪) : M ≃ₗ[R] N := by
  classical
  exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun 𝔪 : MaximalSpectrum R => tors R M 𝔪)
      (isInternal_tors R M)).symm.trans <|
    (DFinsupp.mapRange.linearEquiv e).trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun 𝔪 : MaximalSpectrum R => tors R N 𝔪)
      (isInternal_tors R N))

section KDim

variable (K : Type*) [Field K] [Algebra K R] [Module K M] [IsScalarTower K R M]
  [Module.Finite K R] [Module.Finite K M]

/-- The residue field of a finite `K`-algebra is finite over `K`. -/
instance (𝔪 : MaximalSpectrum R) : Module.Finite K (resField R 𝔪) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ K 𝔪.asIdeal).toLinearMap
    Ideal.Quotient.mk_surjective

/-- The `𝔪`-torsion of a finite `K`-module is finite over `K`. -/
instance (𝔪 : MaximalSpectrum R) : Module.Finite K (tors R M 𝔪) :=
  Module.Finite.of_injective ((tors R M 𝔪).subtype.restrictScalars K) (tors R M 𝔪).injective_subtype

include K in
/-- The `𝔪`-torsion part is finite over the residue field `R ⧸ 𝔪` when `M` is finite over `K`. -/
theorem finite_tors_resField (𝔪 : MaximalSpectrum R) :
    Module.Finite (resField R 𝔪) (tors R M 𝔪) :=
  Module.Finite.of_restrictScalars_finite K (resField R 𝔪) (tors R M 𝔪)

/-- The `K`-, residue-field- and torsion-module actions form a scalar tower. -/
instance (𝔪 : MaximalSpectrum R) : IsScalarTower K (resField R 𝔪) (tors R M 𝔪) :=
  inferInstance

/-- `dim_K M[𝔪] = dim_K (R ⧸ 𝔪) * dim_{R ⧸ 𝔪} M[𝔪]`. -/
theorem finrank_tors (𝔪 : MaximalSpectrum R) :
    Module.finrank K (resField R 𝔪) * Module.finrank (resField R 𝔪) (tors R M 𝔪) =
      Module.finrank K (tors R M 𝔪) :=
  haveI := finite_tors_resField R M K 𝔪
  Module.finrank_mul_finrank K (resField R 𝔪) (tors R M 𝔪)

/-- The residue field has positive `K`-dimension. -/
theorem finrank_resField_pos (𝔪 : MaximalSpectrum R) : 0 < Module.finrank K (resField R 𝔪) :=
  Module.finrank_pos

variable {M} {N : Type*} [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]
  [Module.Finite K N]

/-- Isomorphism of the torsion parts from equality of `K`-dimensions. -/
noncomputable def torsEquivOfFinrank (𝔪 : MaximalSpectrum R)
    (h : Module.finrank K (tors R M 𝔪) = Module.finrank K (tors R N 𝔪)) :
    tors R M 𝔪 ≃ₗ[R] tors R N 𝔪 := by
  haveI := finite_tors_resField R M K 𝔪
  haveI := finite_tors_resField R N K 𝔪
  have h1 := finrank_tors R M K 𝔪
  have h2 := finrank_tors R N K 𝔪
  have hd := finrank_resField_pos R K 𝔪
  have : Module.finrank (resField R 𝔪) (tors R M 𝔪) = Module.finrank (resField R 𝔪) (tors R N 𝔪) :=
    Nat.eq_of_mul_eq_mul_left hd (h1.trans (h.trans h2.symm))
  exact (LinearEquiv.ofFinrankEq _ _ this).restrictScalars R

/-- **Classification of modules over a reduced Artinian algebra.** -/
noncomputable def linearEquivOfFinrank_tors
    (h : ∀ 𝔪 : MaximalSpectrum R, Module.finrank K (tors R M 𝔪) = Module.finrank K (tors R N 𝔪)) :
    M ≃ₗ[R] N :=
  linearEquivOfTors R M fun 𝔪 => torsEquivOfFinrank R K 𝔪 (h 𝔪)

include K in
/-- The `K`-dimensions of the torsion parts add up to `dim_K M`. -/
theorem sum_finrank_tors [Fintype (MaximalSpectrum R)] :
    ∑ 𝔪 : MaximalSpectrum R, Module.finrank K (tors R M 𝔪) = Module.finrank K M := by
  classical
  have e := (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun 𝔪 : MaximalSpectrum R => tors R M 𝔪) (isInternal_tors R M)).symm
  rw [LinearEquiv.finrank_eq (e.restrictScalars K), Module.finrank_directSum]

end KDim

section Faithful

variable {M}

/-- If `R` acts faithfully, every `𝔪`-torsion part is nonzero. -/
theorem tors_ne_bot (hf : ∀ r : R, (∀ m : M, r • m = 0) → r = 0) (𝔪 : MaximalSpectrum R) :
    tors R M 𝔪 ≠ ⊥ := by
  classical
  intro hbot
  have := Fintype.ofFinite (MaximalSpectrum R)
  set I : Ideal R := (Finset.univ.erase 𝔪).inf fun 𝔫 : MaximalSpectrum R => 𝔫.asIdeal with hI
  have hI0 : I = ⊥ := by
    refine (Submodule.eq_bot_iff _ |>.2 fun r hr => hf r fun m => ?_)
    have hm : m ∈ (⨆ 𝔫 : MaximalSpectrum R, tors R M 𝔫) := by
      rw [(isInternal_tors R M).submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction _ (motive := fun x => r • x = 0) hm ?_ (by simp) ?_
    · intro 𝔫 x hx
      by_cases h : 𝔫 = 𝔪
      · subst h
        rw [hbot] at hx
        simp at hx
        simp [hx]
      · have : r ∈ 𝔫.asIdeal := (Finset.inf_le (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩) :
          I ≤ 𝔫.asIdeal) hr
        exact (mem_torsionBySet_iff _ _ |>.1 hx) ⟨r, this⟩
    · intro x y hx hy; simp [hx, hy]
  have : I ≤ 𝔪.asIdeal := by rw [hI0]; exact bot_le
  obtain ⟨𝔫, h𝔫, hle⟩ := (Ideal.IsPrime.inf_le' 𝔪.isMaximal.isPrime).1 this
  have := 𝔫.isMaximal.eq_of_le 𝔪.isMaximal.isPrime.ne_top hle
  exact (Finset.mem_erase.1 h𝔫).1 (MaximalSpectrum.ext this)

end Faithful

end

end NikolovSegal.MS.Forms
