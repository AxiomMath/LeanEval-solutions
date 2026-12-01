module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Conj

/-!
# O2a: the type of a faithful representation of a reduced commutative algebra

Part of the reduction step of orbit count O2a (`BLUEPRINT-MSForms.md` §3, `ctr2a_orbits_sesq`,
`ctr2a_orbits_quad`): the centre `Z = commCenter H` of the commutant of a semisimple `H` is a
commutative reduced finite `K`-algebra (`IsRedComm`), hence a finite product of finite field
extensions of `K`, and its `GL`-conjugacy class is determined by a small combinatorial datum.

## Main definitions and results

* `repType ρ` : the multiset over the maximal ideals `𝔪` of `R` of the pairs
  `(dim_K R/𝔪, dim_K V[𝔪])` for a representation `ρ : R →ₐ[K] End K V`.
* `exists_conj_of_repType_eq` : over a finite field, two faithful representations of reduced finite
  algebras with the same type are conjugate (an algebra isomorphism plus a linear equivalence of `V`
  intertwining them); this is the Skolem–Noether type statement behind the `GL`-classification.
* `repType_valid` : the entries satisfy `1 ≤ d ≤ w` and `∑ w = dim V`.
* `card_fiber_eq_count`, `exists_equiv_of_map_eq` : multiset/fibre bookkeeping (equal multisets of
  values give a value-preserving bijection).

The count of the possible types (`≤ 4 ^ n`, `Orbit2a/Count.lean`) and the combination with the form
count are in `Reduce.lean`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

/-- The cardinality of the fibre of `f` over `x` is the multiplicity of `x` in the multiset of values of
`f`. -/
theorem card_fiber_eq_count {γ X : Type*} [Fintype γ] [DecidableEq X] (f : γ → X) (x : X) :
    Nat.card {a // f a = x} = Multiset.count x ((Finset.univ : Finset γ).val.map f) := by
  classical
  rw [Nat.card_eq_fintype_card, Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
  congr 2
  funext a
  exact propext eq_comm

/-- Equal multisets of values give a value-preserving bijection. -/
theorem exists_equiv_of_map_eq {α β X : Type*} [Fintype α] [Fintype β] (f : α → X) (g : β → X)
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  have hc : ∀ x, Nat.card {a // f a = x} = Nat.card {b // g b = x} := by
    intro x
    rw [card_fiber_eq_count, card_fiber_eq_count, h]
  let e : ∀ x, {a // f a = x} ≃ {b // g b = x} := fun x => Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hc x)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans
    (Equiv.sigmaFiberEquiv g)), fun a => ?_⟩
  simp only [Equiv.trans_apply, Equiv.sigmaFiberEquiv_symm_apply_fst, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply]
  exact (e (f a) ⟨a, rfl⟩).2

section

variable {K V R R' : Type*} [Field K] [AddCommGroup V] [Module K V] [CommRing R] [Algebra K R]
  [CommRing R'] [Algebra K R'] [Finite (MaximalSpectrum R)] [Finite (MaximalSpectrum R')]

/-- The type of a representation: the multiset over maximal ideals `𝔪` of
`(dim_K R/𝔪, dim_K V[𝔪])`. -/
noncomputable def repType (ρ : R →ₐ[K] Module.End K V) : Multiset (ℕ × ℕ) :=
  letI := Fintype.ofFinite (MaximalSpectrum R)
  (Finset.univ : Finset (MaximalSpectrum R)).val.map fun 𝔪 =>
    (Module.finrank K (resField R 𝔪), Module.finrank K (tors R (Rep ρ) 𝔪))

/-- **Same type implies conjugate.** -/
theorem exists_conj_of_repType_eq [Finite K] [Module.Finite K V] [Module.Finite K R]
    [Module.Finite K R'] [IsReduced R] [IsReduced R']
    (ρ : R →ₐ[K] Module.End K V) (ρ' : R' →ₐ[K] Module.End K V)
    (h : repType ρ = repType ρ') :
    ∃ (ψ : R ≃ₐ[K] R') (f : V ≃ₗ[K] V), ∀ (r : R) (v : V), f (ρ r v) = ρ' (ψ r) (f v) := by
  letI := Fintype.ofFinite (MaximalSpectrum R)
  letI := Fintype.ofFinite (MaximalSpectrum R')
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_eq _ _ h
  have h1 : ∀ 𝔪, Module.finrank K (resField R 𝔪) = Module.finrank K (resField R' (σ 𝔪)) :=
    fun 𝔪 => (Prod.ext_iff.1 (hσ 𝔪)).1.symm
  have h2 : ∀ 𝔪, Module.finrank K (tors R (Rep ρ) 𝔪) =
      Module.finrank K (tors R' (Rep ρ') (σ 𝔪)) := fun 𝔪 => (Prod.ext_iff.1 (hσ 𝔪)).2.symm
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_of_maximalSpectrum_equiv K σ h1
  obtain ⟨f, hf⟩ := exists_linearEquiv_conj ρ ρ' ψ σ hψ h2
  exact ⟨ψ, f, hf⟩

/-- Validity of the type of a faithful representation of a reduced finite algebra:
`1 ≤ d ≤ w` for all entries and `∑ w = dim V`. -/
theorem repType_valid [Finite K] [Module.Finite K V] [Module.Finite K R] [IsReduced R]
    (ρ : R →ₐ[K] Module.End K V) (hρ : Function.Injective ρ) :
    (∀ p ∈ repType ρ, 1 ≤ p.1 ∧ p.1 ≤ p.2) ∧
      ((repType ρ).map Prod.snd).sum = Module.finrank K V := by
  have := IsArtinianRing.of_finite K R
  letI := Fintype.ofFinite (MaximalSpectrum R)
  have hf : ∀ r : R, (∀ m : Rep ρ, r • m = 0) → r = 0 := fun r hr =>
    hρ (by rw [map_zero]; exact LinearMap.ext fun v => hr v)
  constructor
  · intro p hp
    obtain ⟨𝔪, -, rfl⟩ := Multiset.mem_map.1 hp
    have h1 := finrank_resField_pos R K 𝔪
    have h2 := finrank_tors R (Rep ρ) K 𝔪
    haveI := finite_tors_resField R (Rep ρ) K 𝔪
    haveI : Nontrivial (tors R (Rep ρ) 𝔪) := Submodule.nontrivial_iff_ne_bot.2 (tors_ne_bot R hf 𝔪)
    have h3 : 0 < Module.finrank (resField R 𝔪) (tors R (Rep ρ) 𝔪) := Module.finrank_pos
    refine ⟨h1, ?_⟩
    simp only
    rw [← h2]
    exact Nat.le_mul_of_pos_right _ h3
  · unfold repType
    rw [Multiset.map_map]
    have := sum_finrank_tors R K (M := Rep ρ)
    exact (Finset.sum_eq_multiset_sum _ _).symm.trans this

end

end NikolovSegal.MS.Forms
