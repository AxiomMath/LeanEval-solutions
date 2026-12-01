module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Fg
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Consts
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Local
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.PoleOnly
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Places

set_option maxSynthPendingDepth 3

/-!
# Surjectivity of vertical prime divisors onto places (book 6.4.7, Step B)

Proof (no graph closure needed): let `V ⊊ F` be a place.  `FibresB.exists_pole_only_at` gives
`h ∈ F`, `h ∉ V`, `h ∈ W` for every other place `W`.  `h` is transcendental over `k` (algebraic
elements are integral, hence in `V`), so by algebraic Hartogs on the normal proper `X`
(`KLOS.exists_pole`) it has a pole along a prime divisor `y`.  Then `F ∩ 𝒪_{X,y}` is a place
not containing `h`, hence equals `V`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem exists_vertical_of_place_aux (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) :
    letI := functionFieldAlgebra f
    ∀ V : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ V) → V ≠ ⊤ →
    ∃ y : CodimOne X, pVertical f F y ∧
      (∀ a : F, a ∈ V ↔ (a : X.functionField) ∈ pRing f F y.1) := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : Algebra.EssFiniteType k F := FibresB.essFiniteType_pencilField hX F hF
  intro V hkV hV
  obtain ⟨g, hgV, hg⟩ := FibresB.exists_pole_only_at F hF V hV hkV
  have hgt : Transcendental k (g : X.functionField) := by
    intro hal
    have hal' : IsAlgebraic k g :=
      (isAlgebraic_algebraMap_iff (R := k) (S := F) (A := X.functionField) (a := g)
        Subtype.val_injective).1 hal
    exact hgV (FibresB.Places.mem_of_isIntegral V hkV hal'.isIntegral)
  obtain ⟨y, hy⟩ := exists_pole hX hgt
  have hkW : ∀ c : k, algebraMap k F c ∈ FibresB.pVal F y.2 := fun c =>
    FibresB.algebraMap_mem_locRing f c y.1
  have hgW : g ∉ FibresB.pVal F y.2 := hy
  have hVW : FibresB.pVal F y.2 = V := by
    by_contra hne
    exact hgW (hg _ hkW hne)
  have hvert : pVertical f F y := (FibresB.isVertical_iff F y.2).2 (hVW ▸ hV)
  refine ⟨y, hvert, fun a => ?_⟩
  rw [← hVW, show (pRing f F y.1) = pencilRing F y.1 from rfl, FibresB.mem_pencilRing_iff]
  constructor
  · intro h
    exact ⟨a, rfl, h⟩
  · rintro ⟨b, hb, h⟩
    have : b = a := Subtype.ext hb
    exact this ▸ h

end KLOS.HP647.Leaf

end
