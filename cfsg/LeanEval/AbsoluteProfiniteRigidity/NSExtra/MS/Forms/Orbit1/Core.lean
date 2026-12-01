module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs

/-!
# Orbit count O1: generic tools

Blueprint node: O1 of `BLUEPRINT-MSForms.md` §3 (`totIso_orbits_sesq`, `totIso_orbits_quad` in
`Forms/Orbit1.lean`): the totally isotropic subspaces of a given dimension (and, for quadratic
forms in characteristic `2`, of a given singular dimension) of a nondegenerate form form a single
orbit of the isometry group, by Witt's extension theorem (the classification and Witt theorems for
finite fields are imported from team 27's `FormsWitt`, not reproved here).  This file contains only
the form-independent plumbing used by `Orbit1.lean`.

## Main results

* `subspaceOrbitBound_of_invariant`: if an invariant with finitely many values separates orbits
  then there are few orbits;
* `exists_GL_of_equiv`, `exists_GL_map_eq`: linear automorphisms of `ι → K` come from `GL ι K`;
* `splitEquiv`, `exists_eq_one_of_ne_zero`, `finrank_ker_of_ne_zero`: splitting a space along a
  nonzero functional;
* `exists_equiv_functional`: two functionals of the same type (both zero or both nonzero) on spaces
  of equal dimension are conjugate under a linear isomorphism.

## References

* E. Witt, *Theorie der quadratischen Formen in beliebigen Körpern*, J. reine angew. Math. 176
  (1937) (Witt's extension theorem).
* M. Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76
  (1984); P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*, LMS
  Lecture Note Ser. 129, Chapter 2 (forms, isometry groups, Witt's lemma).
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- If an invariant taking values in a finset `S` determines the `G`-orbit among members of `𝒲`,
then `𝒲` lies in at most `S.card` orbits. -/
theorem subspaceOrbitBound_of_invariant {α : Type*} (G : Subgroup (GL ι K))
    (𝒲 : Set (Submodule K (ι → K))) (inv : Submodule K (ι → K) → α) (S : Finset α) (b : ℕ) (hb : S.card ≤ b)
    (hS : ∀ W ∈ 𝒲, inv W ∈ S)
    (h : ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, inv W = inv W' → ∃ g ∈ G, gmap g W = W') :
    SubspaceOrbitBound G 𝒲 b := by
  classical
  let rep : α → Submodule K (ι → K) := fun a =>
    if hex : ∃ W ∈ 𝒲, inv W = a then hex.choose else ⊥
  refine ⟨rep '' (S : Set α), ?_, ?_⟩
  · calc Nat.card (rep '' (S : Set α)) = (rep '' (S : Set α)).ncard := Nat.card_coe_set_eq _
      _ ≤ (S : Set α).ncard := Set.ncard_image_le (Finset.finite_toSet S)
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ b := hb
  · intro W hW
    have hex : ∃ W' ∈ 𝒲, inv W' = inv W := ⟨W, hW, rfl⟩
    have hr : rep (inv W) = hex.choose := by simp only [rep, dif_pos hex]
    refine ⟨rep (inv W), ⟨inv W, hS W hW, rfl⟩, ?_⟩
    rw [hr]
    obtain ⟨g, hg, hgW⟩ := h _ hex.choose_spec.1 W hW hex.choose_spec.2
    exact ⟨g, hg, hgW⟩

/-- Every linear automorphism of `ι → K` is given by a matrix in `GL ι K`. -/
theorem exists_GL_of_equiv (g : (ι → K) ≃ₗ[K] (ι → K)) :
    ∃ h : GL ι K, ∀ v, (h : Matrix ι ι K) *ᵥ v = g v := by
  refine ⟨⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap, ?_, ?_⟩, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    convert LinearMap.toMatrix'_id (R := K) (n := ι)
    ext v; simp
  · rw [← LinearMap.toMatrix'_comp]
    convert LinearMap.toMatrix'_id (R := K) (n := ι)
    ext v; simp
  · intro v
    simp [LinearMap.toMatrix'_mulVec]

/-- If the matrix `h : GL ι K` agrees with the linear automorphism `g`, then `gmap h W` is the image
`W.map g`. -/
theorem gmap_eq_map (h : GL ι K) (g : (ι → K) ≃ₗ[K] (ι → K))
    (hg : ∀ v, (h : Matrix ι ι K) *ᵥ v = g v) (W : Submodule K (ι → K)) :
    gmap h W = W.map (g : (ι → K) →ₗ[K] (ι → K)) := by
  unfold gmap
  congr 1
  ext v
  simp [hg]

/-- Every linear automorphism `g` of `ι → K` is given by some `h : GL ι K`, and then `gmap h W = W.map
g` for every subspace `W`. -/
theorem exists_GL_map_eq (g : (ι → K) ≃ₗ[K] (ι → K)) (W : Submodule K (ι → K)) :
    ∃ h : GL ι K, (∀ v, (h : Matrix ι ι K) *ᵥ v = g v) ∧
      gmap h W = W.map (g : (ι → K) →ₗ[K] (ι → K)) := by
  obtain ⟨h, hh⟩ := exists_GL_of_equiv g
  exact ⟨h, hh, gmap_eq_map h g hh W⟩

end Generic

section Functional

variable {K : Type*} [Field K]

/-- Splitting of a space along a functional with a vector of value `1`. -/
def splitEquiv {W : Type*} [AddCommGroup W] [Module K W] (ℓ : W →ₗ[K] K) (w₁ : W)
    (h : ℓ w₁ = 1) : W ≃ₗ[K] LinearMap.ker ℓ × K where
  toFun x := (⟨x - ℓ x • w₁, by simp [LinearMap.mem_ker, h]⟩, ℓ x)
  invFun p := p.1.1 + p.2 • w₁
  map_add' x y := by
    ext
    · simp [smul_add, add_smul]; abel
    · simp
  map_smul' c x := by
    ext
    · simp [smul_sub, smul_smul]
    · simp
  left_inv x := by simp
  right_inv p := by
    obtain ⟨⟨k, hk⟩, t⟩ := p
    have hk' : ℓ k = 0 := hk
    ext
    · simp [h, hk']
    · simp [h, hk']

/-- The `K`-coordinate of `splitEquiv ℓ w₁ h x` is `ℓ x`. -/
theorem splitEquiv_snd {W : Type*} [AddCommGroup W] [Module K W] (ℓ : W →ₗ[K] K) (w₁ : W)
    (h : ℓ w₁ = 1) (x : W) : (splitEquiv ℓ w₁ h x).2 = ℓ x := rfl

/-- General fact: a nonzero linear functional `ℓ` on a vector space over a field takes the value `1`
at some vector (rescale a vector with `ℓ w ≠ 0`). -/
theorem exists_eq_one_of_ne_zero {W : Type*} [AddCommGroup W] [Module K W] {ℓ : W →ₗ[K] K}
    (hℓ : ℓ ≠ 0) : ∃ w, ℓ w = 1 := by
  by_contra hcon
  push Not at hcon
  apply hℓ
  ext x
  by_contra hx
  apply hcon ((ℓ x)⁻¹ • x)
  simp [inv_mul_cancel₀ (show ℓ x ≠ 0 from hx)]

/-- General fact (rank-nullity): the kernel of a nonzero linear functional on a finite-dimensional
vector space has codimension one. -/
theorem finrank_ker_of_ne_zero {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ℓ : W →ₗ[K] K} (hℓ : ℓ ≠ 0) :
    Module.finrank K (LinearMap.ker ℓ) + 1 = Module.finrank K W := by
  obtain ⟨w, hw⟩ := exists_eq_one_of_ne_zero hℓ
  have hr : LinearMap.range ℓ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨c • w, by simp [hw]⟩
  have := LinearMap.finrank_range_add_finrank_ker ℓ
  rw [hr, finrank_top, Module.finrank_self] at this
  omega

/-- Two functionals on spaces of equal dimension, both zero or both nonzero, are conjugate. -/
theorem exists_equiv_functional {W W' : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [AddCommGroup W'] [Module K W'] [FiniteDimensional K W']
    (e : Module.finrank K W = Module.finrank K W') (ℓ : W →ₗ[K] K) (ℓ' : W' →ₗ[K] K)
    (h : ℓ = 0 ↔ ℓ' = 0) : ∃ f : W ≃ₗ[K] W', ∀ x, ℓ' (f x) = ℓ x := by
  by_cases h0 : ℓ = 0
  · have h0' : ℓ' = 0 := h.mp h0
    refine ⟨LinearEquiv.ofFinrankEq W W' e, fun x => ?_⟩
    simp [h0, h0']
  · have h0' : ℓ' ≠ 0 := fun h' => h0 (h.mpr h')
    obtain ⟨w, hw⟩ := exists_eq_one_of_ne_zero h0
    obtain ⟨w', hw'⟩ := exists_eq_one_of_ne_zero h0'
    have hk : Module.finrank K (LinearMap.ker ℓ) = Module.finrank K (LinearMap.ker ℓ') := by
      have := finrank_ker_of_ne_zero h0
      have := finrank_ker_of_ne_zero h0'
      omega
    let k := LinearEquiv.ofFinrankEq _ _ hk
    refine ⟨(splitEquiv ℓ w hw).trans ((k.prodCongr (LinearEquiv.refl K K)).trans
      (splitEquiv ℓ' w' hw').symm), fun x => ?_⟩
    have := splitEquiv_snd ℓ' w' hw'
      ((splitEquiv ℓ' w' hw').symm ((k.prodCongr (LinearEquiv.refl K K)) (splitEquiv ℓ w hw x)))
    simpa [splitEquiv_snd] using this.symm

end Functional

end NikolovSegal.MS.Forms
