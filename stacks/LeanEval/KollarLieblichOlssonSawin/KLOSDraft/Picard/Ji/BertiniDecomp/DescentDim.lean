module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.KrullDimension.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.DescentDimAux

set_option maxSynthPendingDepth 3

/-!
# Krull dimension of the closure of a set of rational points under field extension

Pure commutative algebra used in the descent `dim_badTan_le` (Ji Lemma 2.13) from `k̄` to `k`.
-/

@[expose] public noncomputable section

namespace KLOS.Ji

open KLOS.Bertini

/-- Monotonicity of the dimension of the closure in the set of points. -/
theorem ringKrullDim_vanishingIdeal_mono {K : Type*} [Field K] {σ : Type*} {S T : Set (σ → K)}
    (h : S ⊆ T) :
    ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K S) ≤
      ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K T) := by
  have hle : MvPolynomial.vanishingIdeal K T ≤ MvPolynomial.vanishingIdeal K S :=
    MvPolynomial.vanishingIdeal_anti_mono h
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle)

/-- **Dimension of the Zariski closure of rational points does not drop under field extension.**
Let `K ⊇ k`, `V` a finite-dimensional `k`-space, `W` a finite-dimensional `K`-space and `φ : V → W` a
`k`-semilinear map sending a `k`-basis of `V` to a `K`-basis of `W` (injective, `K`-span `⊤`,
equal dimensions).  For `S ⊆ V`, with `A = k[x]/I_k(coords S)` and `B = K[y]/I_K(coords φ(S))`
we have `dim A ≤ dim B`.
Proof: in the coordinates of the basis `φ(b_i)` the points `φ(S)` are the `k`-rational points
`coords S ⊆ kᴺ ⊆ Kᴺ`, and changing basis in `W` is a `K`-linear automorphism of `Kᴺ` (so preserves
the dimension of `K[y]/I_K`).  For `S' ⊆ kᴺ`, `I_K(S') = I_k(S') ⊗_k K` (write `F = Σ eᵢ Fᵢ` in a
`k`-basis `eᵢ` of `K`; `F` vanishes on `S'` iff each `Fᵢ` does), so `K[y]/I_K(S') = A ⊗_k K` is
faithfully flat over `A = k[x]/I_k(S')`, and going-down lifts chains of primes of `A` to `A ⊗ K`,
giving `dim A ≤ dim (A ⊗ K)`. -/
theorem ringKrullDim_le_of_semilinear_coords {k K : Type*} [Field k] [Field K] [Algebra k K]
    {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (φ : V →ₛₗ[algebraMap k K] W) (hinj : Function.Injective φ)
    (hspan : Submodule.span K (Set.range φ) = ⊤)
    (hdim : Module.finrank K W = Module.finrank k V) (S : Set V) (T : Set W)
    (hST : φ '' S ⊆ T) :
    ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' S)) ≤
      ringKrullDim (MvPolynomial (Fin (Module.finrank K W)) K ⧸
        MvPolynomial.vanishingIdeal K (coords (k := K) '' T)) := by
  classical
  let bV := Module.finBasis k V
  let bW := Module.finBasis K W
  have hφ : ∀ v, φ v = ∑ i, algebraMap k K (bV.repr v i) • φ (bV i) := by
    intro v
    calc φ v = φ (∑ i, bV.repr v i • bV i) := by rw [bV.sum_repr]
      _ = _ := by simp only [map_sum, map_smulₛₗ]
  have hspan' : ⊤ ≤ Submodule.span K (Set.range (φ ∘ bV)) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [hφ v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcard : Fintype.card (Fin (Module.finrank k V)) = Module.finrank K W := by simp [hdim]
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan' hcard
  let c : Module.Basis (Fin (Module.finrank k V)) K W := Module.Basis.mk hli hspan'
  have hc : ∀ s, c.equivFun (φ s) = algebraMap k K ∘ coords (k := k) s := by
    intro s
    have : φ s = c.equivFun.symm (algebraMap k K ∘ coords (k := k) s) := by
      rw [hφ s, Module.Basis.equivFun_symm_apply]
      simp [c, coords, bV]
    rw [this, LinearEquiv.apply_symm_apply]
  let M : (Fin (Module.finrank k V) → K) ≃ₗ[K] (Fin (Module.finrank K W) → K) :=
    c.equivFun.symm.trans bW.equivFun
  have hM : M '' (c.equivFun '' T) = coords (k := K) '' T := by
    rw [Set.image_image]
    refine Set.image_congr fun w _ => ?_
    simp only [M, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  calc _ ≤ ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) K ⧸
        MvPolynomial.vanishingIdeal K ((fun s => algebraMap k K ∘ s) '' (coords (k := k) '' S))) := by
          have := ringKrullDim_quot_le_ringKrullDim_quot_map (K := K)
            (MvPolynomial.vanishingIdeal k (coords (k := k) '' S))
          rwa [← MvPolynomial.vanishingIdeal_map_algebraMap] at this
    _ ≤ ringKrullDim (MvPolynomial (Fin (Module.finrank k V)) K ⧸
        MvPolynomial.vanishingIdeal K (c.equivFun '' T)) := by
          refine ringKrullDim_vanishingIdeal_mono ?_
          rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          exact ⟨φ s, hST ⟨s, hs, rfl⟩, hc s⟩
    _ ≤ _ := by
          have := ringKrullDim_vanishingIdeal_le_of_linearEquiv M (c.equivFun '' T)
          rwa [hM] at this

end KLOS.Ji
