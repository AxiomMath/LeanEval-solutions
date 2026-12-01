module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Inst
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Factorization

set_option maxSynthPendingDepth 3

/-!
# Sections vanishing on a closed subscheme vanish at its points (proved version of
`KLOS.Bertini.Tuple.mem_zeroLocus_of_mem_VS`)

If the pullback of `s` to `I.subscheme` is `0`, then `I.subschemeι` factors through the zero scheme
of `s` (universal property of the zero scheme), so `I.support ⊆ Z(s).support`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.Tuple.Proved

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

theorem mem_zeroLocus_of_mem_vanishingSections' (I : X.IdealSheafData) (m : ℤ)
    (s : vanishingSections k f I L m) (x : X) (hx : x ∈ I.support) :
    x ∈ zeroLocus (tensorPowModule X L m) (sec s) := by
  haveI := KLOS.Bertini.S16.flf_one (tensorPowModule X L m)
  have h : pullbackGlobalSections I.subschemeι (tensorPowModule X L m) (sec s) = 0 :=
    (mem_vanishingSections_iff k f I L m _).1 s.2
  obtain ⟨g, hg⟩ := (Stacks.Chow.SectionZeroScheme.pullbackGlobalSections_eq_zero_iff_factorsThrough
    (tensorPowModule X L m) 1 (sec s) I.subschemeι).1 h
  have hx' : x ∈ (I.support : Set X) := hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx'
  obtain ⟨y, rfl⟩ := hx'
  show _ ∈ ((zeroSchemeOfSection X (tensorPowModule X L m) (sec s)).support : Set X)
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨g y, by rw [← hg]; rfl⟩

/-- Same statement as `KLOS.Bertini.Tuple.mem_zeroLocus_of_mem_VS`, with `VS f L P m` unfolded
(to avoid importing `External.lean`; `VS` is an `abbrev` for exactly this). -/
theorem mem_zeroLocus_of_mem_VS (P : Set X) (m : ℤ) 
    (s : vanishingSections k f (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m) (x : X) (hx : x ∈ P) :
    x ∈ zeroLocus (tensorPowModule X L m) (sec s) := by
  refine mem_zeroLocus_of_mem_vanishingSections' f L _ m s x ?_
  have h2 := Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)
  have : x ∈ ((Scheme.IdealSheafData.vanishingIdeal
      (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)).support : Set X) := by
    rw [h2]; exact subset_closure hx
  exact this

end KLOS.Bertini.Tuple.Proved

end
