module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123MW
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Group
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Descent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Jacobian
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.LangNeron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.NodesBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Small.Curve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Small.Point
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Small.Pullback
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom

set_option maxSynthPendingDepth 3

/-!
# Node N2b: `Pic` of a smooth projective geometrically connected curve over a field f.g. over `ℚ`
# is finitely generated (Lang–Néron / Mordell–Weil)

See `blueprint/B-mordellWeil.md` for the dependency graph and difficulty estimates.

Structure:
* `B0`–`B1` bridge the hypotheses of `KLOS.Neron.pic_fg_of_curve` to those of StacksDraft's curve
  Picard theory (`schemePicard`, `picardDegree`, `IsCurve`, ...).
* `R1`–`R2` reduce to `Pic⁰` of a *pointed* curve over a finite Galois extension.
* `M-MW` is the Mordell–Weil theorem for pointed curves over fields f.g. over `ℚ`; it is proved
  from `M-weak` (weak Mordell–Weil), `M-ht` (a Néron–Tate-type height with Northcott) and the
  proved descent lemma `fg_of_height_descent`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil

/-! ### The Mordell–Weil theorem for pointed curves (research-level core) -/

/-- (M-weak) **Weak Mordell–Weil** over a number field: for a smooth projective geometrically
irreducible curve with a rational point over a number field `L`, `Pic⁰(C)/2 Pic⁰(C)` is finite.
(Kummer theory for `J[2]`, a model of `J` over a ring of `S`-integers with good reduction,
finiteness of units and class groups.) -/
theorem weak_mordell_weil (L : Type u) [Field L] [NumberField L]
    (C : Scheme.{u}) (f : C ⟶ Spec (.of L)) [IsCurve L f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety L f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of L) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    Finite (picardDegreeZero L f hdim ⧸
      (nsmulAddMonoidHom (α := picardDegreeZero L f hdim) 2).range) :=
  KLOS.MordellWeil.Weak.weak_mordell_weil_of_av L C f hdim σ hσ

/-- (M-ht) **Néron–Tate-type height with Northcott** on `Pic⁰(C)` for a pointed curve over a
number field `L`: a function `h ≥ 0` with finitely many classes of height `≤ B`,
`h(x+y) ≤ 2h(x) + C_y` and `4h(x) ≤ h(2x) + C`. -/
theorem exists_height (L : Type u) [Field L] [NumberField L]
    (C : Scheme.{u}) (f : C ⟶ Spec (.of L)) [IsCurve L f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety L f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of L) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ h : picardDegreeZero L f hdim → ℝ, (∀ x, 0 ≤ h x) ∧ (∀ B : ℝ, {x | h x ≤ B}.Finite) ∧
      (∀ y, ∃ c : ℝ, ∀ x, h (x + y) ≤ 2 * h x + c) ∧ (∃ c : ℝ, ∀ x, 4 * h x ≤ h (2 • x) + c) :=
  KLOS.MordellWeil.Height.exists_height_pointed L C f hdim σ hσ

/-- (M-MW) **Mordell–Weil for pointed curves over a number field**: `Pic⁰(C)` is finitely
generated. -/
theorem picardDegreeZero_fg_of_pointed (L : Type u) [Field L] [NumberField L]
    (C : Scheme.{u}) (f : C ⟶ Spec (.of L)) [IsCurve L f]
    [IsProper f] [Smooth f] [GeometricallyIrreducible f] [IsProjectiveVariety L f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of L) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    AddGroup.FG (picardDegreeZero L f hdim) := by
  obtain ⟨h, h0, hN, hb, hd⟩ := exists_height L C f hdim σ hσ
  exact fg_of_height_descent h h0 hN hb hd (weak_mordell_weil L C f hdim σ hσ)

/-! ### Induction on the transcendence degree -/

/-- Mordell–Weil for pointed curves over every field of characteristic `0` and transcendence
degree `d` over `ℚ` that is finitely generated over `ℚ`; by induction on `d`: `d = 0` is the number
field case, `d + 1` uses `exists_regular_subfield` and the Lang–Néron step `mw_of_langNeron`. -/
theorem picardFG_of_trdeg (d : ℕ) :
    ∀ (L : Type u) [Field L] [CharZero L], Algebra.EssFiniteType ℚ L →
      Algebra.trdeg ℚ L = d → PicardFG L := by
  induction d with
  | zero =>
    intro L _ _ hL htr
    haveI : Algebra.IsAlgebraic ℚ L := trdeg_eq_zero_iff.mp (by simpa using htr)
    haveI := Algebra.finite_of_essFiniteType_of_isAlgebraic (F := ℚ) (E := L)
    haveI : NumberField L := ⟨⟩
    intro C f _ _ _ _ _ hdim σ hσ
    exact picardDegreeZero_fg_of_pointed L C f hdim σ hσ
  | succ d ih =>
    intro L _ _ hL htr
    obtain ⟨F, hF, hFfg, hFtr, hKF, hKtr⟩ := exists_regular_subfield L hL d (by simpa using htr)
    haveI := hKF
    refine KLOS.Descent.E123.mw_of_langNeron_of_nodes F L hF hKtr ?_
    intro F' _ _ _
    haveI : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
    haveI := hFfg
    haveI : Algebra.EssFiniteType F F' := inferInstance
    haveI : Algebra.EssFiniteType ℚ F' := Algebra.EssFiniteType.comp ℚ F F'
    refine ih F' inferInstance ?_
    have h0 : Algebra.trdeg F F' = 0 := trdeg_eq_zero
    rw [← trdeg_add_eq ℚ F (A := F'), h0, hFtr, add_zero]

/-- **Mordell–Weil–Lang–Néron for pointed curves** over a field finitely generated over `ℚ`:
`Pic⁰(C)` is finitely generated. -/
theorem picardDegreeZero_fg_of_pointed_fg (L : Type u) [Field L] [CharZero L]
    (hL : Algebra.EssFiniteType ℚ L) (C : Scheme.{u}) (f : C ⟶ Spec (.of L)) [IsCurve L f]
    [IsProper f] [Smooth f] [GeometricallyIrreducible f] [IsProjectiveVariety L f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of L) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    AddGroup.FG (picardDegreeZero L f hdim) := by
  have : Algebra.trdeg ℚ L < Cardinal.aleph0 := trdeg_lt_aleph0 ℚ L
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp this
  exact picardFG_of_trdeg d L hL hd C f hdim σ hσ

end KLOS.MordellWeil

end
