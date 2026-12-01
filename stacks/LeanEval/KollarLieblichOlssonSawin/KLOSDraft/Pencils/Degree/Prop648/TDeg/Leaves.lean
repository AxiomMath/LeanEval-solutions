module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Split
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.BasePencil
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.SmallCurve
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.OdPoint
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.PencilCurveModel
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree

set_option maxSynthPendingDepth 3

/-!
# Sorried leaves for `TDeg/Facts.lean` (book 6.1.7, 6.1.11, 6.2.6)

Each leaf is a precisely stated classical fact; `TDeg/Degree.lean` and `TDeg/Count.lean` derive
the two EXTERNAL facts of `Facts.lean` from them.

* `exists_pencilCurve` — **the geometric input** (book 6.1.7/6.1.11): the parameter curve `Γ` of
  the pencil field `F` (smooth projective model of `F/k`) and the morphisms `C → Γ` on the curves
  `C` missing the base locus; compatibility with fibres and with the fibre divisors.
* `intersectionNumber_OD_point` — `deg 𝒪_Γ(m·t) = m [κ(t):k]` on a proper regular curve
  (Stacks 0BEU applied to the effective Cartier divisor `m t`, plus `(1 · Spec κ) = [κ:k]`).
* `curve_infinite`, `fibre_finite_of_dominant`, `fieldDeg_eq_degreeOver`, `residueDegree_pos` —
  small facts on curves, used by `Count.lean`.
* `eq_pBase_of_isTPencilWith` — the base locus `B` of the t-pencil `pTPencil f F` is `pBase f F`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

/-- **EXTERNAL (book 6.1.7, 6.1.11).**  The parameter curve of a pencil `F` and the restrictions
of `X ⇢ Γ` to the curves missing the base locus.  Proof plan: `Γ` = the regular projective curve
with function field `F` (`F/k` f.g. of transcendence degree one); the places of `F` are the
closed points of `Γ`, `pl y` is the closed point with local ring `pRing y`; the rational map
`X ⇢ Γ` is defined on `X \ B` (`B = pBase` = the points where `F ∩ 𝒪_{X,x} = k`; there
`F ∩ 𝒪_{X,x}` is the local ring of a point of `Γ` dominated by `𝒪_{X,x}`), hence restricts to
`C ⟶ Γ` for `C ∩ B = ∅`; the fibre compatibility is `pFibre y = {x | pRing x ≤ pRing y}`; and
`Δ_y = Σ e_{y'}[y']` (`e_{y'} = ord_{y'}(ϖ)` for a uniformizer `ϖ` of `pRing y`) is the divisor
of zeros of `ϖ` near the fibre, i.e. the pullback of the Cartier divisor `[pl y]`. -/
theorem exists_pencilCurve (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f) :
    Nonempty (PencilCurve f F) :=
  Leaf.exists_pencilCurve_proof hX F hF

/-- **EXTERNAL (Stacks 0BEU + 0BEQ for `dim 0`).**  On a proper regular integral curve `Γ` over
`k`, the invertible sheaf `𝒪_Γ(m·t)` of a closed point `t` has degree `m [κ(t) : k]`. -/
theorem intersectionNumber_OD_point {Γ : Scheme.{u}} [IsIntegral Γ] [IsLocallyNoetherian Γ]
    [IsNormal Γ] (gΓ : Γ ⟶ Spec (.of k)) [IsProper gΓ] (hdim : topologicalKrullDim Γ = 1)
    (t : CodimOne Γ) (m : ℕ) (hΓ : Div.IsLocPrincipal (Pi.single t (m : ℤ) : Div Γ)) :
    haveI := OD_isInvertibleModule hΓ
    intersectionNumber k gΓ (𝟙 Γ) 1 hdim.le (fun _ => OD (Pi.single t (m : ℤ) : Div Γ)) =
      m * Stacks.EtaleCohomology.residueDegree gΓ t.1 :=
  Leaf.intersectionNumber_OD_point_proof gΓ hdim t m hΓ

/-- **EXTERNAL (book 6.3.1 + N-V5, N-V3).**  The base locus `B` of the t-pencil `pTPencil f F` of a
non-composite pencil field is `pBase f F`: all but finitely many members are the irreducible
fibres, `tSupp D = pFibre y` (`pFibre_eq_iUnion`), and two fibres over distinct places meet exactly
in `pBase` (`pFibre_inter_eq_pBase`); `pTPencil` has infinitely many members. -/
theorem eq_pBase_of_isTPencilWith (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    (hFc : F.IsRelClosed f) (𝒟 : Set (Set (CodimOne X))) (h𝒟 : 𝒟 = pTPencil f F) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) : B = pBase f F :=
  Leaf.eq_pBase_of_isTPencilWith_proof hX F hF hFc 𝒟 h𝒟 B hB

/-- A curve (a point of height `1`) has infinitely many points: an integral scheme of dimension
one, of finite type over a field, has infinitely many closed points (Jacobson / Nullstellensatz). -/
theorem curve_infinite (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (c : X) (hc : IsCurvePt c) :
    (closure {c} : Set X).Infinite :=
  Leaf.curve_infinite_proof f c hc

/-- A dominant morphism of integral proper curves over `k` has finite fibres (they are proper
closed subsets of an irreducible noetherian space of dimension one, hence finite), so it is
quasi-finite. -/
theorem fibre_finite_of_dominant {C Γ : Scheme.{u}} [IsIntegral C] [IsIntegral Γ]
    (pC : C ⟶ Spec (.of k)) (pΓ : Γ ⟶ Spec (.of k)) [IsProper pC] [IsProper pΓ] (g : C ⟶ Γ)
    (hg : g ≫ pΓ = pC) [IsDominant g] (hC : topologicalKrullDim C = 1)
    (hΓ : topologicalKrullDim Γ = 1) :
    LocallyQuasiFinite g ∧ ∀ t : Γ, IsClosed ({t} : Set Γ) → (g.base ⁻¹' {t}).Finite :=
  Leaf.fibre_finite_of_dominant_proof pC pΓ g hg hC hΓ

/-- `[K(C):K(Γ)]` computed by `fieldDeg` (stalk map at the generic point) is `degreeOver`. -/
theorem fieldDeg_eq_degreeOver {C Γ : Scheme.{u}} [IsIntegral C] [IsIntegral Γ] (g : C ⟶ Γ)
    [LocallyOfFiniteType g] [IsDominant g] (h : g.base (genericPoint C) = genericPoint Γ) :
    fieldDeg g h = degreeOver g :=
  Leaf.fieldDeg_eq_degreeOver_proof g h

/-- A closed point of a scheme of finite type over `k` has residue field finite over `k`, hence
positive residue degree (Nullstellensatz). -/
theorem residueDegree_pos {Γ : Scheme.{u}} (gΓ : Γ ⟶ Spec (.of k)) [LocallyOfFiniteType gΓ]
    (t : Γ) (ht : IsClosed ({t} : Set Γ)) : 0 < Stacks.EtaleCohomology.residueDegree gΓ t :=
  Leaf.residueDegree_pos_proof gΓ t ht

end KLOS.P648.TDeg

end
