module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Neron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Ci
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# General complete intersections detect linear similarity (book 8.5.10, 8.5.12)

`X` is an `NPVar`. For an ample invertible `A` and sections `sᵢ ∈ H⁰(X, A^{mᵢ})` the set-theoretic
complete intersection is `ciSet s = ⋂ Z(sᵢ)`.

* `exists_generic_ci_detects` (8.5.10): for `m ≫ 0`, general ample complete intersections of
  dimension `≥ 2` are irreducible, of the expected dimension and detect linear similarity to any
  given finite set of prime divisors. Proof: 8.5.9 (a closed `Z` with `Z ∩ Sing X` of codim `≥ 2`
  in `Z`, `Cl(X) → Cl(Z)` injective, `Supp(D ∩ Z)` irreducible detects linear similarity) +
  Lefschetz 10.2.5 + Bertini 10.1.2, 10.1.3, 10.1.16.
* `exists_generic_curves_detect` (8.5.12): the same for complete intersection *curves*, with
  `m₁ ≫ m₂, …`; proof: reduce to a normal surface `S` by 8.5.10, choose a pencil with prescribed
  base points (Gaps G5, G6), apply 8.4.7 (`relations_of_base_points`) and 8.5.11
  (`detectsLinSim_of_rank_one`).
* `exists_disjoint_curves_detect`: two such curves, for two prime divisors, can be chosen
  disjoint (dimension count, `dim X ≥ 3`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **Lemma 8.5.10.** -/
theorem exists_generic_ci_detects (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    (n : ℕ) (hn : topologicalKrullDim X = n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : 1 ≤ c) (hcn : c + 2 ≤ n) (xs : Finset (CodimOne X)) :
    ∃ a : ℕ, 0 < a ∧ ∃ M : ℕ, ∀ m : Fin c → ℕ, (∀ i, M ≤ m i ∧ a ∣ m i) →
      Lsim.IsZDense f (fun i : Fin c => tpow X A (m i))
        {s | IsIrreducible (ciSet (fun i : Fin c => tpow X A (m i)) s) ∧
          topologicalKrullDim (ciSet (fun i : Fin c => tpow X A (m i)) s) = ((n - c : ℕ) : ℕ∞) ∧
          ∀ x ∈ xs, DetectsLinSim (ciSet (fun i : Fin c => tpow X A (m i)) s) x} := by
  obtain ⟨a, ha, M, hM⟩ := Lsim.ci_generic_good (f := f) hX n hn A hA c hc hcn xs
  refine ⟨a, ha, M, fun m hm => (hM m hm).mono ?_⟩
  rintro s ⟨hirr, hdim, hlef, hxs⟩
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hfin : topologicalKrullDim X ≠ ⊤ := by
    rw [hn]
    intro h
    have : ((n : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := h
    exact ENat.coe_ne_top n (WithBot.coe_injective this)
  exact ⟨hirr, hdim, fun x hx => Lsim.detectsLinSim_of_lefGoodSet hfin _ hlef x (hxs x hx).1
    (hxs x hx).2.1 (hxs x hx).2.2⟩

-- `exists_generic_curves_detect` (book 8.5.12 with a Zariski-open conclusion) was removed: only the
-- dense form `KLOS.Lsim.exists_dense_curves_detect` (DetectProofs/Curves.lean) holds (Néron gives
-- an infinite, not open, set of parameters).

/-- Two prime divisors are detected by *disjoint* closed irreducible curves (dimension count from
`exists_generic_curves_detect`; needs `dim X ≥ 3`). -/
theorem exists_disjoint_curves_detect (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    (hn3 : 3 ≤ topologicalKrullDim X) (x₁ x₂ : CodimOne X) :
    ∃ Z₁ Z₂ : Set X, IsClosed Z₁ ∧ IsClosed Z₂ ∧ IsIrreducible Z₁ ∧ IsIrreducible Z₂ ∧
      Disjoint Z₁ Z₂ ∧ topologicalKrullDim Z₁ = 1 ∧ topologicalKrullDim Z₂ = 1 ∧
      DetectsLinSim Z₁ x₁ ∧ DetectsLinSim Z₂ x₂ :=
  Lsim.disjoint_curves hX hn3 x₁ x₂

end KLOS

end
