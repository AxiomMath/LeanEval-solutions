module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Serre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.SectionMeets
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
public import StacksFrontier.AlgebraicGeometry.AmplePowers.TensorPowerAmple

set_option maxSynthPendingDepth 3

/-!
# Zero-locus bridge (H3) for the lifting nodes

The `Link` cluster describes the zero set of a section `s` of `L^m` by the complement of
`Stacks.Ample.nonvanishingLocus`; the Bertini cluster by `KLOS.Bertini.zeroLocus`
(support of `zeroSchemeOfSection`).  This file relates the two, shows that an irreducible zero locus
of a nonzero section is a prime divisor (Krull's Hauptidealsatz), and gives the compatibilities with
pullback and nonzero scalars needed to transfer Bertini's theorem.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- **H3a.** The complement of the nonvanishing locus is the support of the zero scheme
(Stacks 01CY / `zeroSchemeOfSection`). -/
theorem compl_nonvanishingLocus_eq (M : X.Modules) [IsInvertibleModule X M] (s : Γ(M, ⊤)) :
    (Stacks.Ample.nonvanishingLocus M s)ᶜ = KLOS.Bertini.zeroLocus M s := by
  ext x
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    (inferInstance : IsInvertibleModule X M)
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x
  simp only [Set.mem_compl_iff, this, not_not]
  rfl

/-- The underlying global section of an element of `Γ(X, M)` viewed as a `k`-vector space. -/
abbrev secA {M : X.Modules} (a : Stacks.Bertini.globalSections k f M) : Γ(M, ⊤) := a

/-- **H3b.** The zero locus is unchanged by a nonzero scalar. -/
theorem zeroLocus_smul (M : X.Modules) [IsInvertibleModule X M]
    (c : k) (hc : c ≠ 0) (a : Stacks.Bertini.globalSections k f M) :
    KLOS.Bertini.zeroLocus M (secA (c • a)) = KLOS.Bertini.zeroLocus M (secA a) := by
  rw [← compl_nonvanishingLocus_eq M, ← compl_nonvanishingLocus_eq M]
  congr 1
  have key := Stacks.Ample.nonvanishingLocus_smul M (Stacks.Bertini.baseRingHom k f c) (secA a)
  have key' : Stacks.Ample.nonvanishingLocus M (secA (c • a)) =
      ↑(X.basicOpen (Stacks.Bertini.baseRingHom k f c)) ∩ Stacks.Ample.nonvanishingLocus M (secA a) :=
    key
  have hu : IsUnit (Stacks.Bertini.baseRingHom k f c : Γ(X, ⊤)) :=
    (IsUnit.mk0 c hc).map (Stacks.Bertini.baseRingHom k f)
  rw [key', X.basicOpen_of_isUnit hu]
  simp

/-- **H3c.** Nonvanishing locus and pullback (`Stacks.NonvanishingPullback.preimage_nonvanishingLocus`). -/
theorem nonvanishingLocus_pullbackGlobalSections {Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules)
    [IsInvertibleModule X M] (s : Γ(M, ⊤)) :
    Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback g).obj M)
        (pullbackGlobalSections g M s) = g ⁻¹' Stacks.Ample.nonvanishingLocus M s :=
  (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections g M s).symm

/-- **H3d.** A nonzero section of an invertible module over an integral locally noetherian scheme
whose zero locus is irreducible (in particular nonempty) has the closure of a codimension-one point as zero locus
(Krull's Hauptidealsatz applied at the generic point of the zero locus). -/
theorem exists_codimOne_of_irreducible {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (M : X.Modules) [IsInvertibleModule X M] (s : Γ(M, ⊤))
    (hs : s ≠ 0)
    (hirr : IsIrreducible (Stacks.Ample.nonvanishingLocus M s)ᶜ) :
    ∃ H : CodimOne X, (Stacks.Ample.nonvanishingLocus M s)ᶜ = PD H := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    (inferInstance : IsInvertibleModule X M)
  have hσ : (Scheme.Modules.sectionsTopEquiv M s).eval (op ⊤) = s := by
    have := Scheme.Modules.sectionsTopEquiv_val M s (op ⊤)
    simpa using this
  have hD := Stacks.Divisors.isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero X M
    (Scheme.Modules.sectionsTopEquiv M s) (by rw [hσ]; exact hs)
  rw [hσ] at hD
  set D := Stacks.Divisors.zeroScheme X M s with hDdef
  have hZ : (Stacks.Ample.nonvanishingLocus M s)ᶜ = Set.range D.subschemeι.base := by
    rw [compl_nonvanishingLocus_eq, Scheme.IdealSheafData.range_subschemeι]
    rfl
  -- irreducibility of the zero scheme
  have hemb := D.subschemeι.isClosedEmbedding
  have hirr' : IsIrreducible (Set.range D.subschemeι.base) := hZ ▸ hirr
  haveI : IrreducibleSpace D.subscheme := by
    haveI := Subtype.irreducibleSpace hirr'
    exact (Homeomorph.irreducibleSpace_iff (id hemb.isEmbedding.toHomeomorph)).mpr inferInstance
  have hgen : ∃ Z : irreducibleComponents D.subscheme,
      IsGenericPoint (genericPoint D.subscheme) (Z : Set D.subscheme) :=
    ⟨⟨Set.univ, by simp [irreducibleComponents_eq_singleton]⟩, genericPoint_spec _⟩
  have hdim := AlgebraicGeometry.ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor D hD
    (genericPoint D.subscheme) hgen
  have hcoh : Order.coheight (D.subschemeι.base (genericPoint D.subscheme)) = 1 := by
    have := (ringKrullDim_stalk_eq_coheight (D.subschemeι.base (genericPoint D.subscheme))).symm.trans
      hdim
    exact_mod_cast this
  refine ⟨⟨D.subschemeι.base (genericPoint D.subscheme), hcoh⟩, ?_⟩
  rw [hZ]
  show _ = closure {D.subschemeι.base (genericPoint D.subscheme)}
  rw [← Set.image_singleton, hemb.isClosedMap.closure_image_eq_of_continuous
    D.subschemeι.base.hom.continuous, (genericPoint_spec D.subscheme).def, Set.image_univ]

/-- **H3e.** On a proper `k`-scheme of dimension `≥ 1`, a section of an ample invertible module has
a nonempty zero locus, i.e. it is not nowhere vanishing (otherwise `M ≅ 𝒪` is
ample, so `X` is quasi-affine and proper, hence finite over `k`, hence of dimension `0`). -/
theorem nonvanishingLocus_ne_univ (h : NPVar X k f) (M : X.Modules) [IsInvertibleModule X M]
    (hM : IsAmple X M) (hdim : (1 : WithBot ℕ∞) ≤ topologicalKrullDim X) (s : Γ(M, ⊤)) :
    Stacks.Ample.nonvanishingLocus M s ≠ Set.univ := by
  haveI := h.isProper
  haveI := h.irreducible
  have hd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim (Set.univ : Set X) := by
    rw [(Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq]
    exact hdim
  obtain ⟨x, hx, -⟩ := Gen.section_meets f M hM s Set.univ isClosed_univ
    (IrreducibleSpace.isIrreducible_univ X) hd
  intro h0
  exact hx (h0 ▸ Set.mem_univ x)

/-- A positive power of an ample invertible module is ample (Stacks 01PT). -/
theorem isAmple_tensorPowModule (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L)
    {m : ℕ} (hm : 0 < m) : IsAmple X (tensorPowModule X L m) :=
  Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple L m hm hL

end KLOS.Link.Lift

end
