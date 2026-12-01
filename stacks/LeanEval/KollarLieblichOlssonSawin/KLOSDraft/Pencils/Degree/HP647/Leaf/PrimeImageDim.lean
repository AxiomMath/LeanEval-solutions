module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeVmap
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.KStrEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.ImageDimOfRatio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsVanish
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeImageDimRatio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeImageDimScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField

set_option maxSynthPendingDepth 3

/-!
# Translating `V ⊆ L κ E` into the linear system `V' ⊆ Γ(X, M)`

`V' = eLin '' V`.  Mobility and `ImageDimGE 2` of `V'` follow from `RatioTrdeg V`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- `V'` has image of dimension `≥ 2`: two algebraically independent ratios `s_i / t`. -/
theorem imageDimGE_map (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : SheafModel S E) (V : Submodule k (L k E)),
    2 ≤ Algebra.trdeg k (ratioField V) →
    Bertini.ImageDimGE 2 (Vmap Mo V) := by
  letI := functionFieldAlgebra f
  intro S Mo V h
  haveI := hX.irreducible
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hc : IsConstantField X k := KLOS.Pdeg.isConstantField_of_npVar' hX
  obtain ⟨t, htV, ht0, s₁, hs₁, s₂, hs₂, hind⟩ := exists_algIndep_ratios V h
  have htne : t ≠ 0 := fun h0 => ht0 (by simp [h0])
  have hg : S.g = f := KStr_g_eq (f := f) S
  refine Bertini.Red.imageDimGE_two_of_isRatio (Vmap Mo V) (t := Mo.eLin t)
    (b := Mo.eLin s₁) (c := Mo.eLin s₂) (Submodule.mem_map_of_mem htV)
    (Submodule.mem_map_of_mem hs₁) (Submodule.mem_map_of_mem hs₂)
    (eta_notMem_zeroLocus Mo htne) (exists_isRatio hc Mo htne s₁)
    (exists_isRatio hc Mo htne s₂) ?_
  have : functionFieldAlgebra S.g = functionFieldAlgebra f := by rw [hg]
  rw [this]
  exact hind

end KLOS.HP647.Leaf

end
