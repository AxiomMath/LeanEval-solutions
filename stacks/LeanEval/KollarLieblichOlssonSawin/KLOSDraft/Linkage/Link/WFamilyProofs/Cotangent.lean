module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Glue2
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Algebra

set_option maxSynthPendingDepth 3

/-!
# Cotangent-space facts for `L-8.8.4`

* `le_finrank_cotangent`: at a closed point of an integral `X` of dimension `n`, locally of finite
  type over `k`, the cotangent space has dimension `≥ n` (Krull's height theorem).
* `span_eq_maximalIdeal_of_indep`: `d = dim 𝔪/𝔪²` elements of `𝔪` with independent classes
  generate `𝔪` (Nakayama).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace KLOS.Link.WF

variable {X : Scheme.{u}}

theorem span_eq_maximalIdeal_of_indep {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {d : ℕ} (t : Fin d → R) (ht : ∀ i, t i ∈ maximalIdeal R)
    (hind : LinearIndependent (ResidueField R)
      (fun i => (maximalIdeal R).toCotangent ⟨t i, ht i⟩))
    (hd : Module.finrank (ResidueField R) (CotangentSpace R) = d) :
    Ideal.span (Set.range t) = maximalIdeal R := by
  have hd' : Submodule.span (ResidueField R)
      ((maximalIdeal R).toCotangent '' (Set.range fun i => (⟨t i, ht i⟩ : maximalIdeal R))) = ⊤ := by
    have h1 : Submodule.span (ResidueField R)
        (Set.range fun i => (maximalIdeal R).toCotangent ⟨t i, ht i⟩) = ⊤ :=
      hind.span_eq_top_of_card_eq_finrank' (by simpa using hd.symm)
    rw [← h1, ← Set.range_comp]
    rfl
  have := CotangentSpace.span_image_eq_top_iff.mp hd'
  have h2 := congrArg (Submodule.map (maximalIdeal R).subtype) this
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h2
  rw [Ideal.submodule_span_eq] at h2
  simpa [Function.comp_def] using h2

theorem le_finrank_cotangent {k : Type u} [Field k] [IsIntegral X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {n : ℕ} (hdim : topologicalKrullDim X = n) (p : X)
    (hp : IsClosed ({p} : Set X)) :
    n ≤ Module.finrank (ResidueField (X.presheaf.stalk p)) (CotangentSpace (X.presheaf.stalk p)) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f p
  have h2 := topologicalKrullDimAt_eq_krullDimOfRing_stalk k X f p hp
  have hring : ringKrullDim (X.presheaf.stalk p) = n := by rw [← h2, ← h1, hdim]
  have h3 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := X.presheaf.stalk p)
  have h4 := Ideal.height_le_spanFinrank (maximalIdeal (X.presheaf.stalk p))
    (maximalIdeal.isMaximal _).ne_top
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h4
  rw [hring] at h3
  have h5 : (maximalIdeal (X.presheaf.stalk p)).height = n := by exact_mod_cast h3
  rw [h5] at h4
  exact_mod_cast h4

end KLOS.Link.WF

end
