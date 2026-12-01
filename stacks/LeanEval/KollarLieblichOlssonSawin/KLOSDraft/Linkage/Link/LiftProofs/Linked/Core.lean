module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Lift

set_option maxSynthPendingDepth 3

/-!
# Core of `exists_linked_of_section` (H6): a mobile system with image of dimension `≥ 2`

For a mobile finite-dimensional system `V ⊔ k a₀` whose rational map has image of dimension `≥ 2`
(`V` the sections vanishing on a closed subscheme), Bertini II (`bertini_irreducible`) gives a
nonzero polynomial `F` such that the zero locus is irreducible when `F ≠ 0`; the affine-translate
trick (`exists_affine_translate`) then finds such a member in `a₀ + V`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

open KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- `ImageDimGE` is monotone in the linear system. -/
theorem ImageDimGE.mono [IrreducibleSpace X] {M : X.Modules} {r : ℕ} {V V' : LinSys f M}
    (h : ImageDimGE r V) (hVV' : V ≤ V') : ImageDimGE r V' := by
  obtain ⟨t, ht, hgen, U, hU, s, hs, g, hg, hind⟩ := h
  exact ⟨t, hVV' ht, hgen, U, hU, s, fun i => hVV' (hs i), g, hg, hind⟩

/-- **Irreducible member in the translate.** -/
theorem exists_irreducible_member [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] [CharZero k]
    [Infinite k] (M : X.Modules) [IsInvertibleModule X M]
    [FiniteDimensional k (Stacks.Bertini.globalSections k f M)] {T : Scheme.{u}} (ι : T ⟶ X)
    (a₀ : Stacks.Bertini.globalSections k f M)
    (hmob : IsMobile (LinearMap.ker (resLin (f := f) ι M) ⊔ Submodule.span k {a₀} : LinSys f M))
    (himg : ImageDimGE 2 (LinearMap.ker (resLin (f := f) ι M) ⊔ Submodule.span k {a₀} : LinSys f M)) :
    ∃ w ∈ LinearMap.ker (resLin (f := f) ι M), IsIrreducible (KLOS.Bertini.zeroLocus M (secA (a₀ + w))) := by
  let W : Submodule k (Stacks.Bertini.globalSections k f M) := LinearMap.ker (resLin (f := f) ι M)
  let U : LinSys f M := W ⊔ Submodule.span k {a₀}
  haveI : FiniteDimensional k U := inferInstance
  have hgen : IsGeneral (k := k) (V := U) (fun s => IsIrreducible (locus s)) :=
    bertini_irreducible f U hmob himg
  obtain ⟨w, hw, hP⟩ := exists_affine_translate (k := k) U W a₀ rfl
    (fun a => IsIrreducible (KLOS.Bertini.zeroLocus M (secA a))) hgen (by
      intro c hc v hv
      rw [Lift.zeroLocus_smul M c hc v]; exact hv)
  exact ⟨w, hw, hP⟩

end KLOS.Link.Lift

end
