module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini

set_option maxSynthPendingDepth 3

/-!
# Linear-algebra glue for `AvoidedByGeneralLine` (helper for `BertiniDecomp`)

The elementary form "a general line of `V` (the span of a general pair `(s, t)`) misses `S`" of
"`S` lies in a closed subset of codimension `≥ 2`" is stable under pull-back along surjective
linear maps (here only stated for the explicit predicate; `KLOS.Ji.AvoidedByGeneralLine` unfolds
to it).
-/

@[expose] public noncomputable section

namespace KLOS.Ji.Glue

open KLOS.Bertini

variable {k : Type*} [Field k] [Infinite k]

/-- A general line of `V'` misses `S` ⟹ a general line of `V` misses `π ⁻¹' S`, for a surjective
linear map `π : V → V'`. -/
theorem lineAvoid_comap {V V' : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup V'] [Module k V'] [FiniteDimensional k V'] (π : V →ₗ[k] V')
    (hπ : Function.Surjective π) {S : Set V'}
    (h : IsGeneral (k := k) (V := V' × V')
      (fun st => ∀ a b : k, (a, b) ≠ (0, 0) → a • st.1 + b • st.2 ∉ S)) :
    IsGeneral (k := k) (V := V × V)
      (fun st => ∀ a b : k, (a, b) ≠ (0, 0) → a • st.1 + b • st.2 ∉ π ⁻¹' S) := by
  have hsurj : Function.Surjective (LinearMap.prodMap π π) := by
    intro p
    obtain ⟨x, hx⟩ := hπ p.1
    obtain ⟨y, hy⟩ := hπ p.2
    exact ⟨(x, y), by simp [hx, hy]⟩
  refine (IsGeneral.comap_surj (k := k) (LinearMap.prodMap π π) hsurj h).mono fun st hst a b hab hmem => ?_
  exact hst a b hab (by simpa using hmem)

end KLOS.Ji.Glue

end
