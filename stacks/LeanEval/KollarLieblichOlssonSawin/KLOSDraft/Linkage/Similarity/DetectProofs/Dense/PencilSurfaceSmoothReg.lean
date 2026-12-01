module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Curves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Basic

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf B2: the regular locus of a good surface, and uniformity of `m₁`-independent statements

* `regLocus_good`: on a normal projective surface the regular locus is open with finite complement
  (openness proved from `isClosed_nonReg`; finiteness is the leaf `finite_nonReg_surface`);
* `isGeneric_univ`: all tuples of sections form a generic set (finite dimensionality, Serre);
* `SurfUniform.of_forall`: a property of the good surface that holds for every `m₁` is uniform.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

section Univ

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- The set of all tuples of sections is generic (the spaces of sections are finite dimensional
since `X` is proper). -/
theorem isGeneric_univ (hX : NPVar X k f) {ι : Type} [Finite ι] (M : ι → X.Modules)
    [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M i)] :
    IsGeneric f M Set.univ := by
  haveI := hX.isProper
  refine ⟨fun i => letI := kModule f (M i)
      haveI : FiniteDimensional k Γ(M i, ⊤) := Serre.finiteDimensional_globalSections_invertible f (M i)
      Module.finrank k Γ(M i, ⊤),
    fun i => letI := kModule f (M i)
      haveI : FiniteDimensional k Γ(M i, ⊤) := Serre.finiteDimensional_globalSections_invertible f (M i)
      Module.finBasis k Γ(M i, ⊤), 1, one_ne_zero, fun _ _ => trivial⟩

variable (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
  (xs : Finset (CodimOne X)) {c : ℕ}

/-- A property of the good surface (for all `m₁`) is uniform: take `a₁ = 1`, `M₂ = 0`, `U = univ`. -/
theorem SurfUniform.of_forall (hX : NPVar X k f)
    (Q : ∀ (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
      [IsClosedImmersion ι] (m₁ : ℕ), Prop)
    (h : ∀ (m' : Fin c → ℕ) (s' : ∀ j, Γ(tpow X A (m' j), ⊤)) (Zs : Scheme.{u})
      [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι],
      CIWit f ι A m' s' xs → ∀ m₁, Q Zs ι m₁) :
    SurfUniform (c := c) f A xs Q :=
  ⟨1, one_pos, 0, fun m' _ => ⟨0, Set.univ, isGeneric_univ hX _,
    fun s' _ Zs _ _ ι _ hw m₁ _ _ => h m' s' Zs ι hw m₁⟩⟩

end Univ

section Reg

variable {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] {k : Type u} [Field k]
  {g : Z ⟶ Spec (.of k)}

/-- On a normal projective surface the regular locus is open with finite complement. -/
def RegLocusQ (Z : Scheme.{u}) : Prop :=
  IsOpen {x : Z | IsRegularLocalRing (Z.presheaf.stalk x)} ∧
    {x : Z | ¬ IsRegularLocalRing (Z.presheaf.stalk x)}.Finite

/-- **Leaf B2(0).**  On a normal projective surface the non-regular points form a finite set.
This is proved as `KLOS.Surf.finite_nonReg` (`KLOSDraft/Pencils/Degree/Surface.lean`), which cannot
be imported here (import cycle through `SimProofs.Prescribed`). -/
theorem finite_nonReg_surface (hZ : NPVar Z k g) (hd : topologicalKrullDim Z = 2) :
    {x : Z | ¬ IsRegularLocalRing (Z.presheaf.stalk x)}.Finite := by
  haveI := hZ.irreducible
  haveI := hZ.isIntegral
  haveI := hZ.isLocallyNoetherian
  haveI := hZ.isProper
  haveI := Pencils.NPVar.compactSpace hZ
  haveI : IsNoetherian Z := isNoetherian_of_isProjectiveHom hZ.proj
  haveI : TopologicalSpace.NoetherianSpace Z := inferInstance
  obtain ⟨S, hS, hsing⟩ := exists_singLocus hZ
  have hcl : ∀ b ∈ S, IsClosed ({b} : Set Z) := by
    intro b hb
    have h := KLOS.height_add_coheight_eq (f := g) b
    rw [hd] at h
    have h2 := hS.2 b hb
    have hh : Order.height b = 0 := by
      have h' : ((2 : ℕ) : ℕ∞) = Order.height b + Order.coheight b := by
        have := WithBot.coe_injective (h.trans (WithBot.coe_add _ _).symm)
        exact_mod_cast this
      by_contra hne
      have h3 : 1 ≤ Order.height b := ENat.one_le_iff_ne_zero.mpr hne
      have : (3 : ℕ∞) ≤ Order.height b + Order.coheight b := by
        calc (3 : ℕ∞) = 1 + 2 := by norm_num
          _ ≤ _ := add_le_add h3 h2
      rw [← h'] at this
      norm_num at this
    exact (isMin_iff_isClosed_singleton b).mp (Order.height_eq_zero.mp hh)
  refine ((KLOS.P648.Step.finite_of_closed_of_closedPts hS.1 hcl)).subset fun x hx => ?_
  exact hsing x (by simpa [KLOS.IsRegPt] using hx)

theorem regLocus_good (hZ : NPVar Z k g) (hd : topologicalKrullDim Z = 2) : RegLocusQ Z := by
  haveI := hZ.isProper
  refine ⟨?_, finite_nonReg_surface hZ hd⟩
  have := KLOS.Ji.CIA.isClosed_nonReg hZ
  have h : IsOpen {p : Z | ¬ KLOS.IsRegPt p}ᶜ := isOpen_compl_iff.mpr this
  convert h using 1
  ext x; simp [KLOS.IsRegPt]

end Reg

end KLOS.Lsim.Dense

end
