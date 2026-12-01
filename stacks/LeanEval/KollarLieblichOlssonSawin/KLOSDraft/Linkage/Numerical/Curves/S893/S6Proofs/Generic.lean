module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs

set_option maxSynthPendingDepth 3

/-!
# A proper scheme over a field has finitely many generic points
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}

theorem isNoetherian_of_isProper [IsProper fC] : IsNoetherian C := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian fC
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace fC
  exact ⟨⟩

theorem closure_mem_irreducibleComponents_of_coheight {c : C} (hc : coheight c = 0) :
    closure {c} ∈ irreducibleComponents C := by
  have hmax : IsMax c := coheight_eq_zero.1 hc
  refine ⟨isIrreducible_singleton.closure, fun Z hZ hle => ?_⟩
  obtain ⟨d, hd⟩ := QuasiSober.sober hZ.closure isClosed_closure
  have h1 : d ⤳ c := by
    rw [specializes_iff_mem_closure, hd.def]
    exact subset_closure (hle (subset_closure rfl))
  have h2 : c ≤ d := h1
  have h3 : d ≤ c := hmax h2
  have h4 : c ⤳ d := h3
  intro z hz
  have : z ∈ closure {d} := by rw [hd.def]; exact subset_closure hz
  exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 h4)) isClosed_closure this

theorem finite_genericPoints' [IsProper fC] : {c : C | coheight c = 0}.Finite := by
  have := isNoetherian_of_isProper (fC := fC)
  have hfin := finite_irreducibleComponents_of_isNoetherian (X := C)
  refine Set.Finite.of_finite_image (f := fun c : C => closure {c}) (hfin.subset ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact closure_mem_irreducibleComponents_of_coheight hc
  · intro a _ b _ h
    exact (inseparable_iff_closure_eq.2 h).eq

end KLOS.S893

end
