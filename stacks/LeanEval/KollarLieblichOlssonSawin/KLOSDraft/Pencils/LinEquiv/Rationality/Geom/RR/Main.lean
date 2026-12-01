module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Arch
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Count
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Lattice
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Dim

set_option maxSynthPendingDepth 3

/-!
# Riemann–Roch lower bound: assembly

A function with a single pole at a place `V`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Rat.RR

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem exists_single_pole_aux (hfg : (⊤ : IntermediateField k F).FG)
    (htr : Algebra.trdeg k F = 1) (V : ValuationSubring F) (hV0 : V ≠ ⊤)
    (hk : ∀ a : k, algebraMap k F a ∈ V) :
    ∃ f : F, Transcendental k f ∧ ∀ V' : ValuationSubring F, V' ≠ ⊤ →
      (∀ a : k, algebraMap k F a ∈ V') → V' ≠ V → f ∈ V' := by
  classical
  have hV : IsPl k V := ⟨hV0, hk⟩
  obtain ⟨t, ht, -, htV⟩ := exists_zero_transcendental hV
  haveI : Module.Finite (IntermediateField.adjoin k {t}) F := finite_adjoin hfg htr ht
  set n := Module.finrank (IntermediateField.adjoin k {t}) F with hn
  have hZ := finite_zeros htr ht
  set S : Finset (ValuationSubring F) := hZ.toFinset with hSdef
  have hSmem : ∀ W, W ∈ S ↔ IsPl k W ∧ t⁻¹ ∉ W := fun W => by simp [hSdef]
  have hVS : V ∈ S := (hSmem V).2 ⟨hV, htV⟩
  obtain ⟨δ, hδ⟩ := exists_lattice ht
  obtain ⟨A, hAdim, hAα, hAβ⟩ := hδ (n * δ + 1)
  haveI : Module.Finite k A := Module.finite_of_finrank_pos (by
    rw [hAdim]
    have : 0 < n := Module.finrank_pos
    positivity)
  obtain ⟨B, hBA, hBreg, hBdim⟩ := count_main htr ht S (fun W hW => (hSmem W).1 hW) hVS
    (n * δ + 1 + δ) A (fun f hf W hW => hAβ f hf W ((hSmem W).1 hW).1 ((hSmem W).1 hW).2)
  have hlt : n < Module.finrank k B := by
    rw [hAdim] at hBdim
    nlinarith
  obtain ⟨f, hfB, hft⟩ := exists_transcendental_of_lt ht B hlt
  refine ⟨f, hft, fun V' hV'0 hV'k hV'V => ?_⟩
  by_cases hu : t⁻¹ ∈ V'
  · exact hAα f (hBA hfB) V' ⟨hV'0, hV'k⟩ hu
  · exact hBreg f hfB V' ((hSmem V').2 ⟨⟨hV'0, hV'k⟩, hu⟩) hV'V

end KLOS.Rat.RR

end
