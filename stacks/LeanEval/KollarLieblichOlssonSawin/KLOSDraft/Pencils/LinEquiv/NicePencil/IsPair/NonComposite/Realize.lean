module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.PoleOnly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Fg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Geometry

set_option maxSynthPendingDepth 3

/-!
# Every place of a pencil field is realized by a vertical prime divisor

Let `F ⊂ K(X)` be a pencil field (`trdeg_k F = 1`), `X` a normal projective variety.  For every
proper valuation subring `V` of `F` containing `k` there is a prime divisor `y` of `X` with
`F ∩ 𝒪_{X,y} = V`.  Proof: otherwise `h ∈ F` with a pole exactly at `V`
(`FibresB.exists_pole_only_at`) lies in every `𝒪_{X,y}` (`y` horizontal: `F ⊂ 𝒪_{X,y}`;
vertical: its place differs from `V`), hence is algebraic over `k` (`Pencils.exists_pole`, algebraic
Hartogs), hence constant, hence in `V`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem exists_vertical_of_place [IsProper f] (hX : NPVar X k f) (F : PencilField f)
    (hF : F.IsPencil f) (V : ValuationSubring F) (hV : V ≠ ⊤)
    (hkV : letI := functionFieldAlgebra f; ∀ c : k, algebraMap k F c ∈ V) :
    ∃ y : CodimOne X, @FibresB.pVal X _ _ (isNormal_of_isNormalScheme hX.normal) k _
      (functionFieldAlgebra f) F y.1 y.2 = V := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : Algebra.EssFiniteType k F := FibresB.essFiniteType_pencilField hX F hF
  by_contra hno
  push Not at hno
  obtain ⟨h, hhV, hhW⟩ := FibresB.exists_pole_only_at F hF V hV hkV
  have hmem : ∀ y : CodimOne X, (h : X.functionField) ∈ Pencils.Ox X y.1 := by
    intro y
    by_cases hv : IsVertical F y
    · have hW : FibresB.pVal F y.2 ≠ ⊤ := (FibresB.isVertical_iff F y.2).1 hv
      have hkW : ∀ c : k, algebraMap k F c ∈ FibresB.pVal F y.2 := fun c =>
        Pencils.functionFieldAlgebra_mem_Ox f y.1 c
      exact hhW _ hkW (hno y)
    · have : pencilRing F y.1 = F.toSubalgebra.toSubring := by
        by_contra h'; exact hv h'
      have h2 : (h : X.functionField) ∈ pencilRing F y.1 := by rw [this]; exact h.2
      exact h2.2
  have hnt : ¬ Transcendental k (h : X.functionField) := by
    intro ht
    obtain ⟨y, hy⟩ := exists_pole hX ht
    exact hy (hmem y)
  have halg : IsAlgebraic k (h : X.functionField) := by
    by_contra hna; exact hnt hna
  obtain ⟨c, hc⟩ := hX.algClosed _ halg
  apply hhV
  have : h = algebraMap k F c := Subtype.ext hc.symm
  rw [this]; exact hkV c

end KLOS.NicePencil.IsPairProof

end
