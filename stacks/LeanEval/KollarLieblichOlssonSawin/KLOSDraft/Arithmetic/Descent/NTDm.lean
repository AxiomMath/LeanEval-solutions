module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTD
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDmStep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertN
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Chart

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# NTD over `ℙᵐ` (`m ≥ 1`): the parked D7 plus the `m`-variable assembly

`neron_torsion_descent_Pm` is the `m`-variable form of `neron_torsion_descent`: for `k` f.g. over `ℚ`,
`K ⊇ k` an arbitrary extension and `π : T → U ⊊ ℙᵐ_k` as in `SettingPn` with `Pic U` torsion, the
rational points of `U` whose affine coordinates (in the standard chart `𝔸ᵐ ⊆ ℙᵐ`) lie in a
*nested Hilbert set* `H ⊆ kᵐ` have the specialization kernel `Ker(Pic T_K → Pic T_{u,K})` torsion.

`IsNestedHilbert k m H`: `H ⊆ kᵐ` is an iterated fibred Hilbert set, i.e. (`m = 0`) nonempty, and
(`m+1`) there is a nested Hilbert `H' ⊆ kᵐ` such that for every `a ∈ H'` the fibre
`{t | (a, t) ∈ H}` contains a one-variable Hilbert set (`IsHilbertSet`).
This is the shape produced by the induction on lines of `Ji/NeronLines.lean`
(see `blueprint/B-descent-HilbertN.md`: the full `m`-variable Hilbert set is *not* available).
Such sets are Zariski dense (`IsNestedHilbert.exists_eval_ne_zero`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules
  KLOS.Neron KLOS.Ji

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- Nested Hilbert sets are Zariski dense: they meet every nonvanishing locus `{g ≠ 0}`. -/
theorem IsNestedHilbert.exists_eval_ne_zero [CharZero k] (hk : KLOS.IsHilbertian k) :
    ∀ (m : ℕ) (H : Set (Fin m → k)), IsNestedHilbert k m H → ∀ g : MvPolynomial (Fin m) k,
      g ≠ 0 → ∃ a ∈ H, MvPolynomial.eval a g ≠ 0
  | 0, H, hH, g, hg => by
    obtain ⟨a, ha⟩ := hH
    refine ⟨a, ha, ?_⟩
    rw [MvPolynomial.eq_C_of_isEmpty g] at hg ⊢
    simpa using hg
  | m + 1, H, hH, g, hg => by
    classical
    obtain ⟨H', hH', hfib⟩ := hH
    set P := MvPolynomial.finSuccEquiv k m g with hP
    have hP0 : P ≠ 0 := by
      intro h0
      exact hg ((MvPolynomial.finSuccEquiv k m).injective (by rw [← hP, h0, map_zero]))
    obtain ⟨a, haH, hac⟩ := IsNestedHilbert.exists_eval_ne_zero hk m H' hH' P.leadingCoeff
      (leadingCoeff_ne_zero.mpr hP0)
    have hQ : P.map (MvPolynomial.eval a) ≠ 0 := by
      intro h0
      apply hac
      have := congrArg (fun q => Polynomial.coeff q P.natDegree) h0
      simpa [Polynomial.coeff_map] using this
    have hinf := IsHilbertSet.infinite hk (hfib a haH)
    obtain ⟨t, ht, htr⟩ := hinf.exists_notMem_finset (P.map (MvPolynomial.eval a)).roots.toFinset
    refine ⟨Fin.cons t a, ht, ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    intro h0
    exact htr (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hQ).2 h0))

/-- **D7 + assembly: NTD over `ℙᵐ`.**  `k` f.g. over `ℚ`, `K ⊇ k` any extension,
`π : T → U ⊊ ℙᵐ_k` as in `SettingPn` with `Pic U` torsion: there is a nested Hilbert set `H ⊆ kᵐ` of
affine coordinates such that every rational point of `U` over a point of `H` is good over `K`.

Reference: Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*, §10.2 (Theorem 10.2.3), which rests on Néron's specialization theorem and the Lang–Néron theorem (Lang, *Fundamentals of Diophantine Geometry*, Ch. 6, Thm 2; Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang–Néron theorem*, Enseign. Math. 52 (2006)). -/
theorem neron_torsion_descent_Pm [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] {m : ℕ} (hm : 1 ≤ m) {U T : Scheme.{u}}
    {j : U ⟶ Pn k m} {π : T ⟶ U} (h : SettingPn k m U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) :
    ∃ H : Set (Fin m → k), IsNestedHilbert k m H ∧
      ∀ a ∈ H, ∀ u : RatPt (j ≫ Pn.toSpec k m), u.1 ≫ j = ptOfCoords a →
        SpecKerTorsionK (j ≫ Pn.toSpec k m) π u K :=
  ntdmStmt hk K hm h hPic

end KLOS.Descent

end
