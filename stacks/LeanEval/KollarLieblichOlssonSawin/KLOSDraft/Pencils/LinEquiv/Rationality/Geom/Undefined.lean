module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.Places

set_option maxSynthPendingDepth 3

/-!
# A base point of the pencil contains no place of `F` in its local ring

If `x ∈ pencilBase F` then no place `V` of `F` satisfies `V ⊆ 𝒪_{X,x}`: for a second place `V'`
and a vertical `y'` over it, `x` lies in the closed fibre of `y'`, so `V ⊆ F ∩ 𝒪_{X,x} ⊆ V'`,
contradicting incomparability of places.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Rat

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k]

theorem not_place_le_stalk [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)} [IsProper f]
    (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ (F : IntermediateField k X.functionField) (_ : Algebra.trdeg k F = 1)
    {x : X} (_ : x ∈ pencilBase F) (V : ValuationSubring F) (_ : IsPlace F V),
    ¬ ∀ v ∈ V, algebraMap F X.functionField v ∈
      Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  letI := functionFieldAlgebra f
  intro F h1 x hx V hV hVx
  obtain ⟨V', hV', hne⟩ := exists_place_ne F h1 V hV
  obtain ⟨y, hy, hyV⟩ := exists_vertical_of_place hX F h1 V' hV'
  have hfib : x ∈ pencilFibre F y := Set.mem_iInter₂.mp hx y hy
  have hle : V.toSubring ≤ V'.toSubring := by
    intro v hv
    have hmem : algebraMap F X.functionField v ∈ pencilRing F x := by
      refine ⟨?_, hVx v hv⟩
      exact v.2
    have := hfib hmem
    rw [hyV] at this
    obtain ⟨w, hw, hwv⟩ := this
    have : w = v := (algebraMap F X.functionField).injective hwv
    exact this ▸ hw
  exact hne (place_le_place F h1 hV hV' hle).symm

end KLOS.Rat

end
