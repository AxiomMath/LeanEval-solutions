module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Props
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Residue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.ZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Reduced

set_option maxSynthPendingDepth 3

/-!
# S4 (consequences): geometric consequences of `ZeroIdealChar`

All statements here take the ideal-level characterisation `ZeroIdealChar` of `Z(s)` as a
hypothesis; the construction of such an `s` is `S4Proofs/Homog.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

/-- (4b') The points of `D_c ∩ Z(s)` are the points of the fibre of `g_c` over `V(q)`. -/
theorem ZeroIdealChar.inter_eq {P : Pencil L m₁} {q : k[X]} {s} (hq : Irreducible q)
    (hs : ZeroIdealChar fC P q s) (c : C) :
    closure {c} ∩
        (Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).support =
      P.Yι c '' {y | P.Yg fC c y = AffLine.pt q hq} := by
  set D := Stacks.Chow.integralComponentAt c with hD
  have key : ∀ y : P.Y c, P.U.ι (morphismRestrict D.subschemeι P.U y) = P.Yι c y := by
    intro y
    have := congrArg (fun h => h y) (morphismRestrict_ι D.subschemeι P.U)
    exact this
  have hcl : closure {c} = Set.range D.subschemeι := by
    rw [D.range_subschemeι, hD, Stacks.Chow.coe_support_integralComponentAt]
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    rw [hcl] at hx1
    obtain ⟨d, rfl⟩ := hx1
    have hU : D.subschemeι d ∈ P.U := hs.1 hx2
    obtain ⟨y, rfl⟩ : d ∈ Set.range (D.subschemeι ⁻¹ᵁ P.U).ι := by
      rw [Scheme.Opens.range_ι]; exact hU
    refine ⟨y, ?_, rfl⟩
    show P.g fC (morphismRestrict D.subschemeι P.U y) = _
    rw [← hs.mem_support_iff hq]
    have e : P.U.ι (morphismRestrict D.subschemeι P.U y) =
        D.subschemeι ((D.subschemeι ⁻¹ᵁ P.U).ι y) := key y
    rw [e]; exact hx2
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hcl]; exact ⟨_, rfl⟩
    · rw [← key]
      exact (hs.mem_support_iff hq _).2 hy

/-- (4d) The fibre of the quasi-finite quasi-compact `g_c` over a point is finite. -/
theorem Pencil.Good.finite_fibre [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    {P : Pencil L m₁} (hP : P.Good fC) (c : C) (hc : coheight c = 0) (t : AffLine k) :
    {y | P.Yg fC c y = t}.Finite := by
  haveI := hP.locallyQuasiFinite hcurve c hc
  haveI : QuasiCompact (P.Yg fC c) := (hP.locallyOfFiniteType_and_quasiCompact c hc).2
  exact (P.Yg fC c).finite_preimage_singleton t

/-- (4d) The generic point of `D_c ∩ U` does not map to a closed point of `𝔸¹`, so a point `y`
over the closed point `V(q)` maps to a point `Yι y ≠ c`. -/
theorem Pencil.Good.Yι_ne [IsProper fC] {P : Pencil L m₁} (hP : P.Good fC) (c : C)
    (hc : coheight c = 0) {q : k[X]} (hq : Irreducible q) (y : P.Y c)
    (hy : P.Yg fC c y = AffLine.pt q hq) : P.Yι c y ≠ c := by
  intro hyc
  haveI := hP.isIntegral_Y c hc
  haveI : IrreducibleSpace (P.Y c) := inferInstance
  haveI : IrreducibleSpace ((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).toScheme :=
    (inferInstance : IrreducibleSpace (P.Y c))
  haveI : IsIntegral (Stacks.Chow.integralComponentAt c).subscheme :=
    Stacks.Chow.isIntegral_integralComponentAt c
  set D := Stacks.Chow.integralComponentAt c
  haveI : IrreducibleSpace D.subscheme := inferInstance
  have hgen : P.Yι c (genericPoint (P.Y c)) = c := by
    have h1 := genericPoint_eq_of_isOpenImmersion (D.subschemeι ⁻¹ᵁ P.U).ι
      (X := (D.subschemeι ⁻¹ᵁ P.U).toScheme) (Y := D.subscheme)
    have h2 := Stacks.Chow.genericPointOf_integralComponentAt c
    show D.subschemeι ((D.subschemeι ⁻¹ᵁ P.U).ι (genericPoint (P.Y c))) = c
    exact (congrArg D.subschemeι h1).trans h2
  have hinj : Function.Injective (P.Yι c) :=
    D.subschemeι.isClosedEmbedding.injective.comp
      (D.subschemeι ⁻¹ᵁ P.U).ι.isOpenEmbedding.injective
  have : y = genericPoint (P.Y c) := hinj (hyc.trans hgen.symm)
  subst this
  have h3 := hP.generic c hc
  rw [hy] at h3
  have h4 : AffLine.pt q hq = genericPoint (AffLine k) := h3
  have h5 : (AffLine.pt q hq : PrimeSpectrum k[X]) = (⊥ : PrimeSpectrum k[X]) := by
    rw [h4]
    exact genericPoint_eq_bot_of_affine (CommRingCat.of k[X])
  have := congrArg PrimeSpectrum.asIdeal h5
  simp only [AffLine.pt] at this
  exact hq.ne_zero (Ideal.span_singleton_eq_bot.1 this)

/-- (4d) Residue fields at points of the fibre: from the bijectivity of `κ(p) → κ(y)`. -/
theorem residue_iso {P : Pencil L m₁} (c : C) {q : k[X]} (hq : Irreducible q)
    (hsplit : IsCompletelySplitAt (P.Yg fC c) (AffLine.pt q hq)) (y : P.Y c)
    (hy : P.Yg fC c y = AffLine.pt q hq) :
    letI := residueAlgebra fC (P.Yι c y)
    haveI := Fact.mk hq
    Nonempty (C.residueField (P.Yι c y) ≃ₐ[k] AdjoinRoot q) := by
  letI A1 := residueAlgebra fC (P.Yι c y)
  haveI : Fact (Irreducible q) := ⟨hq⟩
  haveI : IsPreimmersion (P.Yι c) := by
    unfold Pencil.Yι
    exact isPreimmersion_opens_ι_comp _ _
  have hYι : P.Yι c ≫ fC = P.Yf fC c := by
    exact Category.assoc _ _ _
  have key : ∀ t : AffLine k, t = AffLine.pt q hq →
      letI := residueAlgebra (AffLine.toSpec k) t
      haveI := Fact.mk hq
      Nonempty ((AffLine k).residueField t ≃ₐ[k] AdjoinRoot q) := by
    rintro t rfl
    exact residueField_pt q hq
  letI A2 := residueAlgebra (P.Yf fC c) y
  letI A3 := residueAlgebra (AffLine.toSpec k) (P.Yg fC c y)
  let e1 := residueAlgEquiv (P.Yι c) fC (P.Yf fC c) hYι y
    (residueFieldMap_bijective_of_isPreimmersion _ y)
  let e2 := residueAlgEquiv (P.Yg fC c) (AffLine.toSpec k) (P.Yf fC c)
    (P.Yg_comp_toSpec c) y (hsplit y hy).1
  obtain ⟨e3⟩ := key _ hy
  exact ⟨e1.trans (e2.symm.trans e3)⟩

end KLOS.S893

end
