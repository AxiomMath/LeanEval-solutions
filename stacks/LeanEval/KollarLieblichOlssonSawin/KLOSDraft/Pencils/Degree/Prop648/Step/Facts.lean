module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeBasics.Curves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Kleiman
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.FibreSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.CartierRestrict
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Components
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
public import StacksFrontier.AlgebraicGeometry.Divisors.LocallyPrincipalLowDimensionalPoint
public import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzCompletedStalkDepthCriterion
public import StacksFrontier.AlgebraicGeometry.Divisors.ClosedSubschemeDimensionDrop
public import StacksFrontier.AlgebraicGeometry.Chow.DenominatorQuotients.ComponentIndexDimension

set_option maxSynthPendingDepth 3

/-!
# Facts for the induction step of book 6.4.8 (`cycleDegree_pos_step`)

Sorried **EXTERNAL** facts (standard intersection theory / pencil theory), each with its intended
proof.  They are used in `Step/Main.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Step

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The family `(M, L, …, L)` of `s + 1` invertible sheaves. -/
def famCons (M L : X.Modules) (s : ℕ) : Fin (s + 1) → X.Modules := Fin.cons M fun _ => L

instance famCons_inv (M L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : ℕ) (j : Fin (s + 1)) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (famCons M L s j) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa [famCons] using ‹SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M›
  · simpa [famCons] using ‹SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L›

section

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- **The Cartier-ised fibre** of a `ℚ`-Cartier pencil (book 6.1.7, 6.1.11, 6.2.6 + bridge
`Δ ↦ 𝒪(mΔ)`): an invertible sheaf `M = 𝒪(mΔ)` with its canonical section `t = 1_{mΔ}`, such that

* the zero locus of `t` is the fibre: it contains the base locus `B` and is contained in
  `B ∪ ⋃ members`;
* on curves `c` missing `B` and lying in no member, `p·(M·c) = q·tDeg 𝒟 c` for constants `p, q > 0`;
* the fibre meets every subvariety `closure {z}` of positive dimension in general position.

Proof: `Step/FibreSection.lean`, from `TDeg.tDeg_proportional`/`cycleDegree_OD_nonneg` and the
EXTERNAL facts `exists_vertical_base_subset`, `fibre_meets`, `genVal_odOne_ne_zero`. -/
theorem exists_fibre_section (hX : NPVar X k f) (𝒟 : Set (Set (CodimOne X)))
    (hQ : IsQCartierPencilCof f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B) :
    ∃ (M : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M)
      (t : Γ(M, ⊤)) (p q : ℕ), 0 < p ∧ 0 < q ∧
      B ⊆ zeroSupp M t ∧ zeroSupp M t ⊆ B ∪ ⋃ D ∈ 𝒟, tSupp D ∧
      (∀ c : X, IsCurvePt c → Disjoint (closure {c}) B → (∀ D ∈ 𝒟, c ∉ tSupp D) →
        (p : ℤ) * cycleDegree k f M c = (q : ℤ) * ((tDeg 𝒟 c).toNat : ℤ)) ∧
      (∀ z : X, 1 ≤ height z → InGeneralPosition 𝒟 B z → (closure {z} ∩ zeroSupp M t).Nonempty) := by
  haveI := isNormal_of_isNormalScheme hX.normal
  exact exists_fibre_section_aux hX 𝒟 hQ B hB

/-- **(book 6.4.3.4, Kleiman + Hodge index; now `Hodge.proportional_of_curves_in_general_position`; variant of `degree_proportional_of_off_codimTwo`
using only curves in no member).**  If `a·deg_M = b·deg_L` on the curves missing a codimension-two
closed set `B` and lying in no member of the pencil, then it holds on all curves.  (The proof of
the Hodge leaf only uses general complete-intersection curves, which lie in no member.) -/
theorem proportional_of_curves_in_general_position (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (M L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (a b : ℕ)
    (𝒟 : Set (Set (CodimOne X))) (B : Set X) (hB : IsTPencilWith 𝒟 B)
    (h : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B → (∀ D ∈ 𝒟, c ∉ tSupp D) →
      (a : ℤ) * cycleDegree k f M c = b * cycleDegree k f L c) :
    ∀ c : X, IsCurvePt c → (a : ℤ) * cycleDegree k f M c = b * cycleDegree k f L c :=
  KLOS.P648.Hodge.proportional_of_curves_in_general_position hX d hd1 hdX M L a b 𝒟 B hB h

theorem exists_ample_twist (hX : NPVar X k f) (P : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] :
    ∃ (B : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B),
      Scheme.Modules.IsAmple X B ∧ Scheme.Modules.IsAmple X (AmpleTwist.tens P B) :=
  AmpleTwist.exists_ample_twist hX P

/-- **(E8, Kleiman: numerical equivalence).**  If `a·M ≡ b·L` on all curves, then
`a·(M·L^s·Z) = b·(L^{s+1}·Z)` for every closed subscheme `Z` of dimension `≤ s + 1`.
Proof: `Step/Kleiman.lean` (ample slots by cutting with effective Cartier divisors, then arbitrary
slots by `exists_ample_twist` and additivity). -/
theorem intersection_proportional (hX : NPVar X k f) (M L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (a b : ℕ)
    (h : ∀ c : X, IsCurvePt c → (a : ℤ) * cycleDegree k f M c = b * cycleDegree k f L c)
    (s : ℕ) {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (hZ : topologicalKrullDim Z ≤ ((s + 1 : ℕ) : WithBot ℕ∞)) :
    (a : ℤ) * intersectionNumber k f i (s + 1) hZ (famCons M L s) =
      b * intersectionNumber k f i (s + 1) hZ (fun _ => L) := by
  have hk := prop_general f a b M L h (fun P _ => exists_ample_twist hX P) s s i hZ (fun _ => L)
    (fun j hj => absurd j.2 (by omega))
  have e : intersectionNumber k f i (s + 1) hZ (Fin.cons (α := fun _ => X.Modules) L fun _ : Fin s => L) =
      intersectionNumber k f i (s + 1) hZ (fun _ => L) :=
    intersectionNumber_eq_of_forall_iso k f i (s + 1) hZ _ _ (fun q => ⟨eqToIso (by
      refine Fin.cases ?_ (fun q' => ?_) q <;> simp)⟩)
  rw [e] at hk
  exact hk

end

end KLOS.P648.Step

end
