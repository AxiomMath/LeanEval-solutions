module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Common
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.PolyRank

set_option maxSynthPendingDepth 3

/-!
# Leaves of `exists_curve_over_residue` (book 10.2.7, 10.2.8, 10.2.9, 10.2.3)

`K = κ(p)`, `X_K = X ×_k Spec K` (`Xres`), `P = {p̃, q̃} ⊂ X_K` the two closed points `range resSec`,
`range resPt`.  The curve `W` is a general complete intersection `⋂_{i<n-1} Z(s_i)` with
`s_i ∈ V_m(P) = H⁰(X_K, L'^m ⊗ I_P)`, `L'` ample on `X_K`.  Genericity statements:
* over `K` (Bertini through points `bertini_points_ci`, + `leaf_gammaK` below);
* over `k` for the `k`-vector space `V_m(P)^{n-1}` (a `K`-space, hence a `k`-space): `leaf_closedImm`
  (the Weil-restriction dimension count 10.2.7 + 10.2.8) and `isGeneral_restrict` (Weil descent of a
  `K`-open to a `k`-open).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Link.Res

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))



/-- **Weil descent** (the `Weil restriction` of a nonempty open): a property general over `K` on a
finite-dimensional `K`-space `E` is general over `k` for any compatible `k`-structure
(`F ∈ K[E]` nonzero; `F̃(t_{ij}) = F(∑_j b_j t_{ij})` has coefficients in `K` and is nonzero; descend with
`exists_descend`, `ResidueProofs/PolyRank.lean`). -/
theorem isGeneral_restrict {K : Type u} [Field K] [Algebra k K] [Module.Finite k K] {E : Type*}
    [AddCommGroup E] [Module K E] [Module k E] [IsScalarTower k K E] [FiniteDimensional K E]
    [FiniteDimensional k E] {P : E → Prop} (h : IsGeneral (k := K) P) : IsGeneral (k := k) P := by
  classical
  obtain ⟨F, hF, hP⟩ := h
  let bK := Module.finBasis k K
  let c := Module.finBasis K E
  let b' := bK.smulTower c
  -- injective substitution
  obtain ⟨j0, hj0⟩ : ∃ j, bK j ≠ 0 := ⟨⟨0, Module.finrank_pos⟩, bK.ne_zero _⟩
  let f : Fin (Module.finrank K E) → MvPolynomial (Fin (Module.finrank k K) × Fin (Module.finrank K E)) K :=
    fun i => ∑ j, MvPolynomial.C (bK j) * MvPolynomial.X (j, i)
  let g : Fin (Module.finrank k K) × Fin (Module.finrank K E) →
      MvPolynomial (Fin (Module.finrank K E)) K :=
    fun p => if p.1 = j0 then MvPolynomial.C (bK j0)⁻¹ * MvPolynomial.X p.2 else 0
  have hcomp : ∀ i, MvPolynomial.bind₁ g (f i) = MvPolynomial.X i := by
    intro i
    simp only [f, map_sum, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, g]
    rw [Finset.sum_eq_single j0]
    · simp [← mul_assoc, ← map_mul, mul_inv_cancel₀ hj0]
    · intro j _ hj; simp [hj]
    · simp
  have hinj : MvPolynomial.bind₁ f F ≠ 0 := by
    intro h0
    have : MvPolynomial.bind₁ g (MvPolynomial.bind₁ f F) = F := by
      rw [MvPolynomial.bind₁_bind₁]
      simp only [hcomp]
      rw [MvPolynomial.bind₁_X_left]; rfl
    rw [h0] at this
    exact hF (by simpa using this.symm)
  obtain ⟨Q, hQ0, hQ⟩ := exists_descend (k := k) (MvPolynomial.bind₁ f F) hinj
  obtain ⟨G, hG0, hG⟩ := exists_poly_of_basis (Module.finBasis k E) b' Q hQ0
  refine ⟨G, hG0, fun s hs => hP s ?_⟩
  have h1 := hQ (b'.repr s) (by rw [← hG]; exact hs)
  have key : (MvPolynomial.eval fun i => (algebraMap k K) ((b'.repr s) i)) (MvPolynomial.bind₁ f F)
      = MvPolynomial.eval (coords s) F := by
    show (MvPolynomial.aeval (R := K) _) (MvPolynomial.bind₁ f F) = (MvPolynomial.aeval (R := K) _) F
    rw [MvPolynomial.aeval_bind₁]
    have hfun : (fun i => (MvPolynomial.aeval (R := K) fun i => (algebraMap k K) ((b'.repr s) i)) (f i)) = coords s := by
      funext i
      simp only [f, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Module.Basis.smulTower_repr, b', coords]
      conv_rhs => rw [show ((Module.finBasis K E).repr s) i = c.repr s i from rfl, ← bK.sum_repr (c.repr s i)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Algebra.smul_def, mul_comm]
    rw [hfun]
  rwa [key] at h1

end KLOS.Link.Res

end
