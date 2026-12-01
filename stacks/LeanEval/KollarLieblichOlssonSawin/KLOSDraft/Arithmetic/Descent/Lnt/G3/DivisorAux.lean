module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.NumTrivChi
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular

set_option maxSynthPendingDepth 3

/-!
# Euler characteristic of the restriction of an invertible sheaf to the zero scheme of a section

For a regular section `s` of an invertible sheaf `N` with zero scheme `D` and `M` invertible,
`χ(D, (M ⊗ N)|_D) = χ(M ⊗ N) - χ(M)` (from `0 → M → M ⊗ N → i_* i^*(M ⊗ N) → 0`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Opposite MonoidalCategory
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Descent.Lnt.G3

open Stacks.SheafOfModules (sheafTensorMonoidal) in
local instance schemeModulesMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

theorem isCoherent_pullback_invertible (D : X.IdealSheafData) (E : X.Modules) [IsNoetherian X]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E] :
    ((Scheme.Modules.pullback D.subschemeι).obj E).IsCoherent := by
  haveI := Stacks.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme X E
  haveI := isFiniteLocallyFreeOfRank_pullback D.subschemeι E 1
  haveI : IsLocallyNoetherian D.subscheme := Scheme.IdealSheafData.isLocallyNoetherian_subscheme D
  exact Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ _

/-- `χ(D, i^* E)` for the closed subscheme `D` with inclusion `i`: the Zariski Euler
characteristic of the coherent sheaf `E|_D = 𝒪_D ⊗ E` on the scheme `D`. -/
def chiRestrict [IsNoetherian X] (D : X.IdealSheafData) (E : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E] : ℤ :=
  haveI := isCoherent_pullback_invertible D E
  eulerCharacteristic k (D.subschemeι ≫ f) ((Scheme.Modules.pullback D.subschemeι).obj E)

theorem chiRestrict_tensor [IsNoetherian X] (N M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (s : N.sections) (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    chiRestrict (k := k) f (zeroScheme X N (s.eval (op ⊤))) (M.tensorObj N) =
      HodgeRR.chiInv f (M.tensorObj N) - HodgeRR.chiInv f M := by
  obtain ⟨h, hS⟩ := shortExact_zeroScheme_twist_of_isRegularSection X N s hs M
  set D := zeroScheme X N (s.eval (op ⊤))
  have c1 : M.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ _
  have c2 : (M.tensorObj N).IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ _
  have c3 := isCoherent_pullback_invertible D (M.tensorObj N)
  have c4 := AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion D.subschemeι
    ((Scheme.Modules.pullback D.subschemeι).obj (M.tensorObj N))
  have h1 : eulerCharacteristic k f (M.tensorObj N) = eulerCharacteristic k f M +
      eulerCharacteristic k f ((Scheme.Modules.pushforward D.subschemeι).obj
        ((Scheme.Modules.pullback D.subschemeι).obj (M.tensorObj N))) :=
    eulerCharacteristic_add_of_shortExact k f hS
  have h2 := eulerCharacteristic_pushforward_of_isClosedImmersion k D.subschemeι f _ c3 c4
  unfold chiRestrict HodgeRR.chiInv
  rw [← h2]
  linarith

theorem chiRestrict_congr [IsNoetherian X] (D : X.IdealSheafData) {E E' : X.Modules}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E'] (e : E ≅ E') :
    chiRestrict (k := k) f D E = chiRestrict (k := k) f D E' := by
  haveI := isCoherent_pullback_invertible D E
  haveI := isCoherent_pullback_invertible D E'
  unfold chiRestrict
  exact eulerCharacteristic_eq_of_iso k _ ((Scheme.Modules.pullback D.subschemeι).mapIso e)

/-- `(H^n ⊗ N⁻¹) ⊗ N ≅ H^n`. -/
def twistCancelIso (A N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    (A.tensorObj (HodgeRR.tpow N (-1))).tensorObj N ≅ A :=
  (α_ A (HodgeRR.tpow N (-1)) N) ≪≫ (A ◁ᵢ (HodgeRR.tpowNegTensorIso N)) ≪≫ (ρ_ A)


theorem numTriv_intersect2_zero [IsIntegral X] (hdim : topologicalKrullDim X = 2) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L inferInstance ∈
        numTrivSubgroup f hdim) (E : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E] :
    KLOS.intersect2 f hdim.le L E = 0 := by
  have := (mem_numTrivSubgroup f hdim).1 hL
    (Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf E inferInstance)
  rwa [pic2_class] at this


end KLOS.Descent.Lnt.G3
end
