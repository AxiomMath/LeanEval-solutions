module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult5
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult6
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult7

set_option maxSynthPendingDepth 3

/-!
# Piece (b): polynomial form with coefficients in a ring `R` (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite

namespace KLOS.MordellWeil.Height.EmbedMult

universe u v w

attribute [local instance] Stacks.SheafOfModules.monoidalCategory
  Stacks.SheafOfModules.monoidalPreadditive Stacks.SheafOfModules.braidedCategory

variable {X : Scheme.{u}} {k : Type u} [Field k] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- **Piece (b), polynomial form over a coefficient ring.**  Let `φ : R →+* Γ(X, 𝒪_X)` (e.g. `R = k`
and the structure map).  There is `N` such that for every `a ≥ N`, every family `s : σ → Γ(L^{⊗ a})`
spanning `Γ(L^{⊗ a})` over `R` (every section is `∑ᵢ cᵢ · sᵢ`, scalars acting through `φ`),
every `n ≥ 1` and every section `t` of `L^{⊗ (n a)}` there is a polynomial `P ∈ R[T_i]`,
homogeneous of degree `n`, with `t = P(s)` in the graded ring `⨁ₙ Γ(L^n)` (evaluation via
`alphaHom`). -/
theorem exists_polynomial_form_alg {R : Type w} [CommRing R] (φ : R →+* Gam X)
    (f : X ⟶ Spec (.of k)) [IsProper f] (hL : Stacks.Ample.IsAmple X L) :
    ∃ N : ℕ, ∀ a, N ≤ a → ∀ {σ : Type v} (s : σ → Sec L a),
      (∀ u : Sec L a, ∃ c : σ →₀ R, u = ∑ i ∈ c.support, scal (φ (c i)) ≫ s i) →
      ∀ n, 1 ≤ n → ∀ t : Sec L (n * a),
        ∃ P : MvPolynomial σ R, P.IsHomogeneous n ∧
          DirectSum.of (fun n : ℕ => Sec L n) (n * a) t =
            MvPolynomial.eval₂ (alphaHom L φ) (fun i => DirectSum.of (fun n : ℕ => Sec L n) a (s i)) P := by
  obtain ⟨N, hN⟩ := exists_piece_mul_le L f hL
  refine ⟨N, fun a ha σ s hs n hn t => ?_⟩
  have hs' : AddSubgroup.closure {z : GR L | ∃ (r : R) (i : σ),
      z = alphaHom L φ r * DirectSum.of (fun n : ℕ => Sec L n) a (s i)} = piece L a := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro z ⟨r, i, rfl⟩
      rw [alphaHom_mul_of]
      exact of_mem_piece L a _
    · rintro x ⟨u, rfl⟩
      obtain ⟨c, rfl⟩ := hs u
      rw [map_sum]
      refine AddSubgroup.sum_mem _ fun i _ => ?_
      rw [← alphaHom_mul_of]
      exact AddSubgroup.subset_closure ⟨c i, i, rfl⟩
  obtain ⟨P, hP, hPe⟩ := exists_homogeneous_poly_alg (alphaHom L φ) (piece L) (piece_mul_mem' L)
    (fun i => DirectSum.of (fun n : ℕ => Sec L n) a (s i)) a hs' (fun m hm => by
      rw [Nat.succ_mul]
      exact hN (m * a) a (le_trans ha (Nat.le_mul_of_pos_left a hm)) ha) n hn _ (of_mem_piece L (n * a) t)
  exact ⟨P, hP, hPe.symm⟩

end KLOS.MordellWeil.Height.EmbedMult

end
