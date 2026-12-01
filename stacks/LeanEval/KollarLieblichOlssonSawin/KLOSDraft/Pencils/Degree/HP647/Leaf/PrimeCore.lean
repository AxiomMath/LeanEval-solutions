module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeImageDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeMobile
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeFromGood
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.ZariskiBridge

set_option maxSynthPendingDepth 3

/-!
# Assembly of Bertini for one section from the generic multiplicity bound
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- A general element of a nonzero finite dimensional space is nonzero. -/
theorem isGeneral_ne_zero {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (h : ∃ v : V, v ≠ 0) : Bertini.IsGeneral (k := k) (V := V) (fun v => v ≠ 0) := by
  obtain ⟨v, hv⟩ := h
  have : ∃ i, (Module.finBasis k V).repr v i ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hv
    apply (Module.finBasis k V).repr.injective
    ext i
    simpa using hc i
  obtain ⟨i, hi⟩ := this
  refine ⟨MvPolynomial.X i, MvPolynomial.X_ne_zero i, fun s hs h0 => hs ?_⟩
  subst h0
  simp [Bertini.coords]

/-- `trdeg ≥ 2` forces `V ≠ 0`. -/
theorem exists_ne_zero_of_trdeg {E : Div X} [Algebra k X.functionField] (V : Submodule k (L k E))
    (h : 2 ≤ Algebra.trdeg k (ratioField V)) : ∃ v : V, v ≠ 0 := by
  by_contra hc
  push Not at hc
  have hE : ratioField V = ⊥ := by
    unfold ratioField
    rw [IntermediateField.adjoin_eq_bot_iff]
    rintro x ⟨a, ha, b, hb, hb0, -⟩
    exfalso
    apply hb0
    have := hc ⟨b, hb⟩
    have h2 : b = 0 := congrArg Subtype.val this
    simp [h2]
  rw [hE] at h
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k X.functionField) = 0 :=
    trdeg_eq_zero_iff.2 inferInstance
  rw [h0] at h
  norm_num at h

/-- **Core of Bertini for one section.**  For a mobile `V ⊆ L(E)` with `ratio` dimension `≥ 2`,
if a general member has all multiplicities `≤ 1`, then a general member is a geometrically integral
prime divisor. -/
theorem gen_prime_core (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E) (V : Submodule k (L k E)) (hR : RatioTrdeg V),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := V)
      (fun t => ∀ y : CodimOne X, divisorOf ((t : L k E) : X.functionField) y + E y ≤ 1) →
    Bertini.IsGeneral (k := k) (V := V)
      (fun t => ∃ y₀ : CodimOne X, divisorOf ((t : L k E) : X.functionField) + E = Div.ofSet {y₀} ∧
        IsGeomIntegralDiv f y₀) := by
  letI := functionFieldAlgebra f
  intro S Mo V hR hmult
  haveI := Mo.toSheafModel.finiteDimensional
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI := hX.isIntegral
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI := S.geometricallyIrreducible
  haveI : IsIntegral X := hX.isIntegral
  haveI := Mo.inv
  haveI := Mo.inv'
  let K := AlgebraicClosure k
  haveI : FiniteDimensional k (Vmap Mo.toSheafModel V) :=
    Module.Finite.map V Mo.toSheafModel.eLin.toLinearMap
  have hmob := isMobile_map hX E S Mo.toSheafModel V hR.2
  have himg := imageDimGE_map hX E S Mo.toSheafModel V (by simpa using hR.1)
  have G1 := Bertini.Step.isGeneral_geometrically_irreducible_locus S.g
    (Vmap Mo.toSheafModel V) hmob himg K inferInstance
  -- transport to `V`
  let e : V ≃ₗ[k] Vmap Mo.toSheafModel V :=
    Mo.toSheafModel.eLin.submoduleMap V
  have G2 := Bertini.IsGeneral.of_linearEquiv e G1
  have hne : ∃ v : V, v ≠ 0 := by
    exact exists_ne_zero_of_trdeg V hR.1
  refine ((G2.and hmult).and (isGeneral_ne_zero hne)).mono ?_
  rintro t ⟨⟨hirr, hm⟩, ht0⟩
  have hf0 : (t : L k E) ≠ 0 := fun h => ht0 (Subtype.ext h)
  have hf0' : ((t : L k E) : X.functionField) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hsupp : Bertini.locus (e t) = (divisorOf ((t : L k E) : X.functionField) + E).supp :=
    Mo.support_eq (t : L k E) hf0
  rw [hsupp] at hirr
  refine prime_of_irreducible_mult hX hdim E S _ hf0' (t : L k E).2 hirr hm ?_
  rw [← hsupp]
  exact TopologicalSpace.Closeds.isClosed (zeroScheme X Mo.M (Mo.e t)).support

end KLOS.HP647.Leaf

end
