module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Sum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# From a geometrically integral zero scheme to a geometrically integral prime divisor

Let `Mo : SheafModel S E` with `E` ample.  If a nonzero section `g` has geometrically integral zero
scheme `Z(g)`, then `div g + E = ofSet {H}` for a prime divisor `H` whose reduced subscheme is
`Z(g)`, in particular `H` is geometrically integral.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem member_of_geomIntegral [IsProper f] (hX : NPVar X k f) {E : Div X} (hE : IsBasisAmple X E)
    :
    letI := functionFieldAlgebra f
    ∀ (Mo : SheafModel (kStr hX) E) (g : L k E), (g : X.functionField) ≠ 0 →
    GeometricallyIntegral ((Stacks.Divisors.zeroScheme X Mo.M (Mo.e g)).subschemeι ≫ f) →
    ∃ H : CodimOne X, IsGeomIntegralDiv f H ∧
      divisorOf (g : X.functionField) + E = Div.ofSet {H} := by
  letI := functionFieldAlgebra f
  intro Mo g hg0 hG
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  set W := Stacks.Divisors.zeroScheme X Mo.M (Mo.e g) with hW
  haveI hWint : IsIntegral W.subscheme :=
    GeometricallyIntegral.isIntegral_of_subsingleton (W.subschemeι ≫ f)
  -- reducedness: coefficients `≤ 1`
  have hgs : g ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  have hred : Mo.IsReducedMember g :=
    ⟨hgs, (inferInstance : GeometricallyReduced (W.subschemeι ≫ f))⟩
  have hle : ∀ y, divisorOf (g : X.functionField) y + E y ≤ 1 :=
    ((Mo.isReducedMember_iff hX.normal hc hE g).1 hred).2
  have hD0 : ∀ y, 0 ≤ divisorOf (g : X.functionField) y + E y :=
    ((mem_L k hc).1 g.2).resolve_left hg0
  -- the support
  have hsupp : (W.support : Set X) = (divisorOf (g : X.functionField) + E).supp := by
    exact Mo.support_eq g hgs
  set x := Stacks.Chow.genericPointOf W hWint with hx
  have hsx : (W.support : Set X) = closure {x} := Stacks.Chow.support_eq_closure_genericPointOf W hWint
  have hxs : x ∈ (divisorOf (g : X.functionField) + E).supp := by
    rw [← hsupp, hsx]; exact subset_closure rfl
  obtain ⟨H, hHne, hxH⟩ := Set.mem_iUnion₂.1 hxs
  have hHx : H.1 = x := by
    have h1 : H.1 ∈ closure {x} := by
      rw [← hsx, hsupp]; exact Set.mem_biUnion hHne (subset_closure rfl)
    have h2 : x ⤳ H.1 := specializes_iff_mem_closure.2 h1
    have h3 : H.1 ⤳ x := specializes_iff_mem_closure.2 hxH
    exact (h3.antisymm h2).eq
  refine ⟨H, ?_, ?_⟩
  · -- geometric integrality of the prime divisor
    have hI : (primeDivisorOf H).idealSheaf = W := by
      show Stacks.Chow.integralComponentAt H.1 = W
      rw [hHx]
      exact Stacks.Chow.integralComponentAt_genericPointOf W hWint
    unfold IsGeomIntegralDiv
    rw [hI]
    exact hG
  · funext y
    have hy := hD0 y
    have hy1 := hle y
    by_cases hyH : y = H
    · subst hyH
      have hne : (divisorOf (g : X.functionField) + E) y ≠ 0 := hHne
      simp only [Pi.add_apply] at hne
      simp [Div.ofSet]
      omega
    · have hz : divisorOf (g : X.functionField) y + E y = 0 := by
        by_contra hne
        have hmem : y.1 ∈ (W.support : Set X) := by
          rw [hsupp]
          exact Set.mem_biUnion (x := y) (by simpa using hne) (subset_closure rfl)
        rw [hsx, ← hHx] at hmem
        exact not_specializes_codimOne H.2 y.2 (fun h => hyH (Subtype.ext h.symm))
          (specializes_iff_mem_closure.2 hmem)
      simp [Div.ofSet, hyH, hz]

end KLOS.FreshPair

end
