module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.MobT
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMDim

set_option maxSynthPendingDepth 3

/-!
# The restricted system `V_Y` has no fixed component
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.Step

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- A codimension-one point of `Y` maps to a non-closed point of `X`. -/
theorem not_isClosed_codimOne [IsProper f] (D : X.IdealSheafData) [IsIntegral (Yof D)]
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X))
    (y : KLOS.CodimOne (Yof D)) : ¬ IsClosed ({(ιY D).base y.1} : Set X) := by
  intro hcl
  have hy : IsClosed ({y.1} : Set (Yof D)) := by
    have : ({y.1} : Set (Yof D)) = (ιY D).base ⁻¹' {(ιY D).base y.1} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => h ▸ rfl, fun h => (ιY D).isClosedEmbedding.isEmbedding.injective h⟩
    rw [this]
    exact hcl.preimage (ιY D).continuous
  haveI : LocallyOfFiniteType (gY f D) := inferInstance
  have h1 := CM.dim_closure_add_coheight (gY f D) y.1
  have h2 : topologicalKrullDim (Yof D) = topologicalKrullDim (D.support : Set X) := by
    have := Tuple.topologicalKrullDim_support_subscheme (Dred D)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
    exact this
  have h3 : topologicalKrullDim (closure {y.1} : Set (Yof D)) ≤ 0 := by
    rw [hy.closure_eq]
    exact topologicalKrullDim_le_zero_of_subsingleton _
  rw [y.2, h2] at h1
  have h4 : topologicalKrullDim (closure {y.1} : Set (Yof D)) + ((1 : ℕ∞) : WithBot ℕ∞) ≤
      0 + ((1 : ℕ∞) : WithBot ℕ∞) := add_le_add_left h3 _
  rw [h1] at h4
  have h5 : (2 : WithBot ℕ∞) ≤ 1 := by simpa using hdim.trans h4
  exact absurd h5 (by decide)

/-- The restricted system `V_Y` has no fixed component. -/
theorem isMobile_VY_aux [IsProper f] (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x})
    (m : ℤ)
    (h : GeneratesOffSupport k f
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)
    (D : X.IdealSheafData) [IsIntegral (Yof D)]
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    IsMobile (VY f L D P m) := by
  intro y
  have hnc := not_isClosed_codimOne (f := f) D hdim y
  have hx := notMem_support_of_not_isClosed P hPf hPc _ hnc
  obtain ⟨t, ht⟩ := exists_sec_notMem_zeroLocus _ m h _ hx
  haveI : IsInvertibleModule X (tensorPowModule X L m) := isInvertibleModule_tensorPowModule X L m
  haveI : IsInvertibleModule (Yof D) (LY L D m) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (ιY D) (tensorPowModule X L m)
  refine ⟨(resY f L D P m t : Γ(LY L D m, ⊤)), ⟨t, rfl⟩, ?_⟩
  show y.1 ∉ zeroLocus (LY L D m)
    (pullbackGlobalSections (ιY D) (tensorPowModule X L m) (sec t))
  rw [notMem_zeroLocus_iff]
  have hnv := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
    (ιY D) (tensorPowModule X L m) (sec t)
  have hx' : (ιY D).base y.1 ∈ nonvanishingLocus (tensorPowModule X L m) (sec t) :=
    (notMem_zeroLocus_iff _ _).1 ht
  have : y.1 ∈ (ιY D).base ⁻¹' nonvanishingLocus (tensorPowModule X L m) (sec t) := hx'
  rw [hnv] at this
  exact this

end KLOS.Bertini.Step

end
