module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.ResidueSep
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Avoid
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# From a geometrically integral `Z(g) ∖ P` to the residual prime divisor

Let `Z = Z(g)` be the zero scheme of a section of `𝒪(E)`, `P` a prime divisor and
`B = Z ∖ P` (`Bertini.offBase Z I(P)`).  If `B` is geometrically integral over `k` then
`div g + E = e·P + G` with `G` a geometrically integral prime divisor, `G ≠ P`, the multiplicity of `G` is one.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs
  Stacks.Chow

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **Geometric integrality descends from the dense open `Z ∖ W` to the integral component of its
generic point** (Stacks 054Q: geometric irreducibility is read off the residue field of the generic
point, which is the same for the open subscheme and the reduced closed subscheme; char `0`). -/
theorem geomIntegral_integralComponent_of_offBase [CharZero k] (I W : X.IdealSheafData)
    [IrreducibleSpace (Bertini.offBase I W)]
    (hB : GeometricallyIntegral (Bertini.offBaseHom f I W)) :
    GeometricallyIntegral ((integralComponentAt
      (I.subschemeι ((I.subschemeι ⁻¹ᵁ (W.support.compl : X.Opens)).ι
        (genericPoint (Bertini.offBase I W))))).subschemeι ≫ f) := by
  haveI : PerfectField k := PerfectField.ofCharZero
  set U : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ (W.support.compl : X.Opens) with hU
  set ηB : U := genericPoint (Bertini.offBase I W) with hηB
  set ξ : X := I.subschemeι (U.ι ηB) with hξ
  haveI hYint : IsIntegral (integralComponentAt ξ).subscheme := isIntegral_integralComponentAt ξ
  haveI : GeometricallyReduced ((integralComponentAt ξ).subschemeι ≫ f) :=
    geometricallyReduced_of_isReduced _
  haveI : GeometricallyIrreducible ((integralComponentAt ξ).subschemeι ≫ f) := by
    have tfaeY := geometricallyIrreducible_tfae_functionField k (integralComponentAt ξ).subscheme
      ((integralComponentAt ξ).subschemeι ≫ f) (genericPoint (integralComponentAt ξ).subscheme)
      (genericPoint_spec _)
    have tfaeB := geometricallyIrreducible_tfae_functionField k (Bertini.offBase I W)
      (Bertini.offBaseHom f I W) ηB (genericPoint_spec _)
    refine (tfaeY.out 1 3).2 ?_
    have hBirr : GeometricallyIrreducible (Bertini.offBaseHom f I W) := inferInstance
    have h1 := (tfaeB.out 1 3).1 hBirr
    have h2 := separableClosure_residue_down f (U.ι ≫ I.subschemeι) ηB ξ rfl h1
    exact separableClosure_residue_up f (integralComponentAt ξ).subschemeι
      (genericPoint (integralComponentAt ξ).subscheme)
      (residueFieldMap_surjective_of_stalk _ _
        (SurjectiveOnStalks.stalkMap_surjective _ _)) ξ
      (genericPointOf_integralComponentAt ξ) h2
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

variable [IsIntegral X] [IsLocallyNoetherian X]
variable [Algebra k X.functionField] {S : KStr X k} {E : Div X}

theorem residual_off_of_geomIntegral [CharZero k] [IsNormal X] (hc : IsConstantField X k)
    (hE : IsBasisAmple X E) (Mo : SheafModel S E) (g : L k E) (hg0 : (g : X.functionField) ≠ 0)
    (P : CodimOne X) (I : X.IdealSheafData) (hI : I = Stacks.Divisors.zeroScheme X Mo.M (Mo.e g))
    (hB : GeometricallyIntegral (Bertini.offBaseHom f I (primeDivisorOf P).idealSheaf)) :
    ∃ G : CodimOne X, G ≠ P ∧ IsGeomIntegralDiv f G ∧
      ∀ y : CodimOne X, y ≠ P → (divisorOf (g : X.functionField) + E) y = Div.ofSet {G} y := by
  obtain ⟨W, hWdef⟩ : ∃ W : X.IdealSheafData, W = (primeDivisorOf P).idealSheaf := ⟨_, rfl⟩
  rw [← hWdef] at hB
  have hWs : (W.support : Set X) = closure {P.1} := by
    rw [hWdef]; exact coe_support_integralComponentAt P.1
  haveI hBint : IsIntegral (Bertini.offBase I W) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Bertini.offBaseHom f I W)
  set U : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ (W.support.compl : X.Opens) with hU
  set ηB : U := genericPoint (Bertini.offBase I W) with hηB
  set z : I.subscheme := U.ι ηB with hz
  set ξ : X := I.subschemeι z with hξ
  have hgs : g ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  have hD0 : ∀ y, 0 ≤ divisorOf (g : X.functionField) y + E y :=
    ((mem_L k hc).1 g.2).resolve_left hg0
  have hsupp : (I.support : Set X) = (divisorOf (g : X.functionField) + E).supp := by
    rw [hI]; exact Mo.support_eq g hgs
  -- points of `U`
  have hmemU : ∀ z' : I.subscheme, z' ∈ U ↔ I.subschemeι z' ∉ closure {P.1} := by
    intro z'
    rw [hU, ← hWs]
    simp only [Scheme.Hom.coe_preimage, Set.mem_preimage]
    exact Iff.rfl
  have hξP : ξ ∉ closure {P.1} := (hmemU z).1 ηB.2
  have hξI : ξ ∈ (I.support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
  have hF2 : ∀ x ∈ (I.support : Set X), x ∉ closure {P.1} → x ∈ closure {ξ} := by
    intro x hx hxP
    rw [← Scheme.IdealSheafData.range_subschemeι] at hx
    obtain ⟨z', rfl⟩ := hx
    have hz'U : z' ∈ U := (hmemU z').2 hxP
    have hgen : (⟨z', hz'U⟩ : U) ∈ closure {ηB} := by
      have h0 : closure {genericPoint (Bertini.offBase I W)} = Set.univ :=
        genericPoint_spec (Bertini.offBase I W)
      have : (⟨z', hz'U⟩ : U) ∈ closure {genericPoint (Bertini.offBase I W)} := by
        rw [h0]; trivial
      exact this
    have hcont : Continuous (fun u : U => I.subschemeι (U.ι u)) :=
      I.subschemeι.continuous.comp U.ι.continuous
    have h1 := image_closure_subset_closure_image hcont ⟨_, hgen, rfl⟩
    rw [Set.image_singleton] at h1
    exact h1
  have hnotP : ∀ y : CodimOne X, y ≠ P → y.1 ∉ closure {P.1} := fun y hyP hcl =>
    not_specializes_codimOne P.2 y.2 (fun h => hyP (Subtype.ext h.symm))
      (specializes_iff_mem_closure.2 hcl)
  have hξD : ξ ∈ (divisorOf (g : X.functionField) + E).supp := by rw [← hsupp]; exact hξI
  obtain ⟨G, hGne, hξG⟩ := Set.mem_iUnion₂.1 hξD
  have hGP : G ≠ P := fun h => hξP (h ▸ hξG)
  have hGI : G.1 ∈ (I.support : Set X) := by
    rw [hsupp]; exact Set.mem_biUnion hGne (subset_closure rfl)
  have hGξ : G.1 = ξ :=
    ((specializes_iff_mem_closure.2 hξG).antisymm
      (specializes_iff_mem_closure.2 (hF2 G.1 hGI (hnotP G hGP)))).eq
  have hothers : ∀ y : CodimOne X, y ≠ P → y ≠ G →
      divisorOf (g : X.functionField) y + E y = 0 := by
    intro y hyP hyG
    by_contra hne
    have hyI : y.1 ∈ (I.support : Set X) := by
      rw [hsupp]; exact Set.mem_biUnion (x := y) hne (subset_closure rfl)
    have h1 := hF2 y.1 hyI (hnotP y hyP)
    rw [← hGξ] at h1
    exact not_specializes_codimOne G.2 y.2 (fun h => hyG (Subtype.ext h.symm))
      (specializes_iff_mem_closure.2 h1)
  -- multiplicity one at `G`
  have hp : I.subschemeι z = G.1 := hGξ.symm
  haveI : IsReduced (Bertini.offBase I W) := inferInstance
  have hred : _root_.IsReduced (I.subscheme.presheaf.stalk z) := by
    have hst : _root_.IsReduced ((↑U : Scheme).presheaf.stalk ηB) := inferInstance
    haveI : IsIso (U.ι.stalkMap ηB) := inferInstance
    exact isReduced_of_injective (U.ι.stalkMap ηB).hom
      ((ConcreteCategory.bijective_of_isIso (U.ι.stalkMap ηB)).1)
  have hle1 := mult_le_one_of_reduced_stalk hc hE Mo g hg0 G I hI z hp hred
  have hle1' : divisorOf (g : X.functionField) G + E G ≤ 1 := hle1
  have hge1 : 1 ≤ divisorOf (g : X.functionField) G + E G := by
    have h1 := hD0 G
    have h2 : divisorOf (g : X.functionField) G + E G ≠ 0 := hGne
    omega
  refine ⟨G, hGP, ?_, ?_⟩
  · have hS2 := geomIntegral_integralComponent_of_offBase (f := f) I W hB
    show GeometricallyIntegral ((integralComponentAt G.1).subschemeι ≫ f)
    rw [hGξ]
    exact hS2
  · intro y hyP
    by_cases hyG : y = G
    · subst hyG
      have h2 : Div.ofSet ({y} : Set (CodimOne X)) y = 1 := by simp [Div.ofSet]
      show divisorOf (g : X.functionField) y + E y = _
      omega
    · have h2 : Div.ofSet ({G} : Set (CodimOne X)) y = 0 := by simp [Div.ofSet, hyG]
      show divisorOf (g : X.functionField) y + E y = _
      have := hothers y hyP hyG
      omega

end KLOS.FreshPair

end
