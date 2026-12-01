module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.Basic
public import Mathlib.RingTheory.SimpleRing.Basic

set_option maxSynthPendingDepth 3

/-!
# Linear algebra for descending a subspace to a subfield

`k₁ ⊆ k` fields, `W` a `k₁`-space, `U` a `k`-space and `e : W → U` semilinear over `k₁ → k`, such
that `e` carries every `k₁`-basis of `W` to a `k`-basis of `U` (flat base change).  A `k`-subspace `V`
of `U` having a basis in `e(W)` is the span of the `e`-image of the `k₁`-span of the preimages, and
`{w | e w ∈ V}` is exactly that `k₁`-span.
-/

@[expose] public section

universe w

namespace KLOS.Ji

variable {k₁ k U : Type*} {W : Type w} [Field k₁] [Field k] [Algebra k₁ k] [AddCommGroup W] [Module k₁ W]
  [AddCommGroup U] [Module k U] (e : W →ₛₗ[algebraMap k₁ k] U)

theorem linearIndependent_of_semilinear_comp {n : ℕ} (u : Fin n → W)
    (h : LinearIndependent k (fun i => e (u i))) : LinearIndependent k₁ u := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro a ha i
  have h1 : ∑ j, algebraMap k₁ k (a j) • e (u j) = 0 := by
    have : e (∑ j, a j • u j) = 0 := by rw [ha, map_zero]
    simpa [map_sum, map_smulₛₗ] using this
  exact (algebraMap k₁ k).injective (by simpa using h _ h1 i)

theorem repr_semilinear {ι : Type*} (b : Module.Basis ι k₁ W) (b' : Module.Basis ι k U)
    (hb : ∀ i, b' i = e (b i)) (w : W) (x : ι) :
    b'.repr (e w) x = algebraMap k₁ k (b.repr w x) := by
  have key : ∀ c : ι →₀ k₁, b'.repr (e (b.repr.symm c)) x = algebraMap k₁ k (c x) := by
    classical
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, map_add, map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, map_add]
    | single i a =>
      have h1 : b.repr.symm (Finsupp.single i a) = a • b i := by
        simp [Module.Basis.repr_symm_apply]
      rw [h1, map_smulₛₗ, ← hb, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Finsupp.single_apply]
      by_cases hix : i = x <;> simp [hix, Algebra.smul_def]
  have := key (b.repr w)
  simpa using this

theorem linearIndependent_of_basis_image (V : Submodule k U) {n : ℕ} (v : Module.Basis (Fin n) k V)
    (u : Fin n → W) (hu : ∀ i, e (u i) = (v i : U)) : LinearIndependent k₁ u := by
  refine linearIndependent_of_semilinear_comp e u ?_
  have := v.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  simpa [Function.comp_def, hu] using this

theorem sumExtend_inl' {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (i : ι) : Module.Basis.sumExtend hs (Sum.inl i) = v i := by
  simp only [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self,
    Equiv.symm_symm, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.Set.sumDiffSubset_apply_inl, Equiv.ofInjective_apply]
  rfl

/-- **Descent of a subspace along a base change.** -/
theorem mem_span_of_mem_subspace
    (hbc : ∀ (ι : Type w) (b : Module.Basis ι k₁ W), ∃ b' : Module.Basis ι k U,
      ∀ i, b' i = e (b i))
    (V : Submodule k U) {n : ℕ} (v : Module.Basis (Fin n) k V) (u : Fin n → W)
    (hu : ∀ i, e (u i) = (v i : U)) (w : W) (hw : e w ∈ V) :
    w ∈ Submodule.span k₁ (Set.range u) := by
  classical
  have hli : LinearIndependent k₁ u := linearIndependent_of_basis_image e V v u hu
  let b := Module.Basis.sumExtend hli
  obtain ⟨b', hb'⟩ := hbc _ b
  have hzero : ∀ y, b.repr w (Sum.inr y) = 0 := by
    intro y
    have h1 : b'.repr (e w) (Sum.inr y) = 0 := by
      have hmem : (⟨e w, hw⟩ : V) = ∑ i, v.repr ⟨e w, hw⟩ i • v i := (v.sum_repr _).symm
      have : e w = ∑ i, v.repr ⟨e w, hw⟩ i • b' (Sum.inl i) := by
        have := congrArg (fun z : V => (z : U)) hmem
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this
        refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [hb', sumExtend_inl', hu]
      rw [this, map_sum]
      simp [Finsupp.finset_sum_apply, Module.Basis.repr_self]
    have h2 := repr_semilinear e b b' hb' w (Sum.inr y)
    rw [h1] at h2
    exact (algebraMap k₁ k).injective (by simpa using h2.symm)
  rw [← b.linearCombination_repr w]
  rw [Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun x hx => ?_
  rcases x with i | y
  · show (b.repr w) (Sum.inl i) • b (Sum.inl i) ∈ _
    have : b (Sum.inl i) = u i := sumExtend_inl' hli i
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · simp [hzero y]

end KLOS.Ji

end
