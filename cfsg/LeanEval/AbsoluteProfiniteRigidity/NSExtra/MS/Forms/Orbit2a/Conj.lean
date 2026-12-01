module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.AlgIso

/-!
# O2a: conjugacy of faithful representations of reduced finite algebras

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (a Skolem–Noether type step: the centres
`Z = commCenter H` with the same `GL`-type are `GL ι K`-conjugate; used in `Orbit2a/Types.lean`).

If two faithful representations `ρ, ρ'` of reduced finite `K`-algebras `R, R'` on a vector space
`V` have matching `K`-dimensions of the `𝔪`-torsion parts along a `K`-algebra isomorphism
`ψ : R ≃ R'`, then `ρ' ∘ ψ` and `ρ` are conjugate by a `K`-linear automorphism of `V`
(`exists_linearEquiv_conj`).  The proof regards `V` as an `R`-module through `ρ` (`Rep ρ`) and
applies the classification of modules over reduced Artinian rings (`Orbit2a/ModIso.lean`).

## References

* Skolem–Noether theorem and semisimple module classification (e.g. Lang, *Algebra*, XVII).
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Submodule

section

variable {K V R : Type*} [Field K] [AddCommGroup V] [Module K V] [CommRing R] [Algebra K R]

/-- `V` as an `R`-module through a representation `ρ`. -/
def Rep (_ : R →ₐ[K] Module.End K V) : Type _ := V

variable (ρ : R →ₐ[K] Module.End K V)

/-- `Rep ρ` carries the additive group structure of `V`. -/
instance : AddCommGroup (Rep ρ) := inferInstanceAs (AddCommGroup V)
/-- `Rep ρ` is a `K`-module as `V` is. -/
instance : Module K (Rep ρ) := inferInstanceAs (Module K V)
/-- `Rep ρ` is an `R`-module through the representation: `r • v = ρ r v`. -/
instance : Module R (Rep ρ) := Module.compHom V ρ.toRingHom
/-- The `K`- and `R`-actions on `Rep ρ` are compatible since `ρ` is `K`-linear. -/
instance : IsScalarTower K R (Rep ρ) where
  smul_assoc a r v := by
    change ρ (a • r) v = a • ρ r v
    simp only [map_smul]
    rfl
/-- `Rep ρ` is finite over `K` when `V` is. -/
instance [Module.Finite K V] : Module.Finite K (Rep ρ) := ‹Module.Finite K V›

/-- The `R`-action on `Rep ρ` is `r • v = ρ r v` (definitional). -/
theorem Rep.smul_def (r : R) (v : Rep ρ) : r • v = (ρ r) v := rfl

variable {R' : Type*} [CommRing R'] [Algebra K R'] (ρ' : R' →ₐ[K] Module.End K V)

section

variable [Module.Finite K V] [Module.Finite K R] [IsReduced R] [Finite K]

/-- **Conjugacy.**  A `K`-algebra isomorphism `ψ : R ≃ R'` of reduced finite algebras carrying the
maximal ideal `𝔪` to `σ 𝔪` and matching the `K`-dimensions of the torsion parts of the
representations `ρ` and `ρ'` makes `ρ` and `ρ' ∘ ψ` conjugate. -/
theorem exists_linearEquiv_conj (ψ : R ≃ₐ[K] R') (σ : MaximalSpectrum R → MaximalSpectrum R')
    (hσ : ∀ (𝔪 : MaximalSpectrum R) (r : R), r ∈ 𝔪.asIdeal ↔ ψ r ∈ (σ 𝔪).asIdeal)
    (hψ : ∀ 𝔪 : MaximalSpectrum R, Module.finrank K (tors R (Rep ρ) 𝔪) =
      Module.finrank K (tors R' (Rep ρ') (σ 𝔪)))
    [IsReduced R'] [Module.Finite K R'] :
    ∃ f : V ≃ₗ[K] V, ∀ (r : R) (v : V), f (ρ r v) = ρ' (ψ r) (f v) := by
  have := IsArtinianRing.of_finite K R
  have := IsArtinianRing.of_finite K R'
  let ρ'' : R →ₐ[K] Module.End K V := ρ'.comp ψ.toAlgHom
  have h : ∀ 𝔪 : MaximalSpectrum R, Module.finrank K (tors R (Rep ρ) 𝔪) =
      Module.finrank K (tors R (Rep ρ'') 𝔪) := by
    intro 𝔪
    rw [hψ 𝔪]
    have hmem : ∀ v : V, (∀ a : 𝔪.asIdeal, ρ'' a v = 0) ↔ (∀ b : (σ 𝔪).asIdeal, ρ' b v = 0) := by
      intro v
      constructor
      · intro H b
        have hr : ψ.symm b ∈ 𝔪.asIdeal := by
          rw [hσ 𝔪]; simpa using b.2
        simpa [ρ''] using H ⟨_, hr⟩
      · intro H a
        exact H ⟨ψ a, (hσ 𝔪 a).1 a.2⟩
    exact (({ toFun := fun x => ⟨x.1, (mem_torsionBySet_iff _ _).2 ((hmem x.1).1
              ((mem_torsionBySet_iff _ _).1 x.2))⟩
              invFun := fun x => ⟨x.1, (mem_torsionBySet_iff _ _).2 ((hmem x.1).2
                ((mem_torsionBySet_iff _ _).1 x.2))⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } :
          tors R (Rep ρ'') 𝔪 ≃ₗ[K] tors R' (Rep ρ') (σ 𝔪))).finrank_eq.symm
  let e := linearEquivOfFinrank_tors R K h
  exact ⟨e.restrictScalars K, fun r v => e.map_smul r v⟩

end

end

end NikolovSegal.MS.Forms
