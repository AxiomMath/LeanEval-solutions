module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Pencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Ratio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Misc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Chart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Fin2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Krull
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.N5a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Field

set_option maxSynthPendingDepth 3

/-!
# Geometry of an ample base point free net on a proper surface (nodes N4, N5)

* `IsRatio` calculus (**N4a**): `IsRatio` is compatible with differences, scalars and quotients.
* `locus_smul` (**N4b**): `Z(cσ) = Z(σ)` for `c ≠ 0`.
* `isClosed_singleton_of_mem_locus_inter` (**N5a**): two independent members of an ample base
  point free net on a proper integral `k`-scheme meet in closed points only.  (Else a curve
  `C ⊆ Z(σ) ∩ Z(σ')` would carry the trivial, but ample, line bundle `L|_C`, the third section of
  the net generating `L` along `C`.)
* `exists_not_isClosed_of_isMaximalIrreducible_locus` (**N5b**): every irreducible component of
  `Z(σ)`, `σ` not vanishing at the generic point of a proper integral surface over a field,
  contains a non-closed point (Krull's Hauptidealsatz: `dim 𝒪_{X,ξ} ≤ 1` at its generic point
  whereas closed points of a surface have `dim 𝒪 = 2`).
* `finiteDimensional_adjoin` (**N5c**): on an integral surface the function field is finite over
  `k(x,y)` for algebraically independent `x, y` (`trdeg = dim`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Jouanolou

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

section Ratio

variable [IrreducibleSpace X]

theorem IsRatio.self {σ : Γ(L, ⊤)} (hσ : genericPoint X ∉ zeroLocus L σ) :
    IsRatio σ σ (1 : X.functionField) := by
  exact Ratio.isRatio_self σ

theorem IsRatio.sub {σ σ₁ σ₂ : Γ(L, ⊤)} {p q : X.functionField}
    (h₁ : IsRatio σ σ₁ p) (h₂ : IsRatio σ σ₂ q) : IsRatio σ (σ₁ - σ₂) (p - q) := by
  exact Ratio.isRatio_sub h₁ h₂

theorem IsRatio.add {σ σ₁ σ₂ : Γ(L, ⊤)} {p q : X.functionField}
    (h₁ : IsRatio σ σ₁ p) (h₂ : IsRatio σ σ₂ q) : IsRatio σ (σ₁ + σ₂) (p + q) := by
  exact Ratio.isRatio_add h₁ h₂

theorem IsRatio.smul (V : LinSys f L) (c : k) {σ : Γ(L, ⊤)} {σ₁ : V} {p : X.functionField}
    (h : IsRatio σ (sec σ₁) p) : letI := KLOS.functionFieldAlgebra f
      IsRatio σ (sec (c • σ₁)) (algebraMap k X.functionField c * p) := by
  exact Ratio.isRatio_smul V c h

/-- Change of denominator: `σ₂/σ₁ = (σ₂/σ)/(σ₁/σ)`. -/
theorem IsRatio.div [IsIntegral X] {σ σ₁ σ₂ : Γ(L, ⊤)} {p q : X.functionField}
    (h₁ : IsRatio σ σ₁ p) (h₂ : IsRatio σ σ₂ q) (hp : p ≠ 0) : IsRatio σ₁ σ₂ (q / p) := by
  exact Ratio.isRatio_div h₁ h₂ hp

theorem IsRatio.zero (σ : Γ(L, ⊤)) : IsRatio σ (0 : Γ(L, ⊤)) (0 : X.functionField) := by
  exact Ratio.isRatio_zero σ

/-- The ratio of two sections is unique when the denominator is nonzero at the generic point. -/
theorem IsRatio.unique [IsIntegral X] {σ σ₁ : Γ(L, ⊤)} {p q : X.functionField}
    (hσ : genericPoint X ∉ zeroLocus L σ) (hp : IsRatio σ σ₁ p) (hq : IsRatio σ σ₁ q) :
    p = q := by
  exact Ratio.isRatio_unique hσ hp hq

/-- If `σ` is nonzero at the generic point and `σ₁ = pσ` with `p ≠ 0`, so is `σ₁`. -/
theorem genericPoint_notMem_zeroLocus_of_isRatio [IsIntegral X] {σ σ₁ : Γ(L, ⊤)} {p : X.functionField}
    (hσ : genericPoint X ∉ zeroLocus L σ) (h : IsRatio σ σ₁ p) (hp : p ≠ 0) :
    genericPoint X ∉ zeroLocus L σ₁ := by
  exact Ratio.notMem_zeroLocus_of_isRatio hσ h hp

end Ratio

/-- Zero loci of sections are closed. -/
theorem isClosed_zeroLocus (s : Γ(L, ⊤)) : IsClosed (zeroLocus L s) := by
  exact Ratio.isClosed_zeroLocus s

/-- A proper `k`-scheme is a noetherian topological space. -/
theorem noetherianSpace_of_isProper [IsProper f] : TopologicalSpace.NoetherianSpace X := by
  exact Misc.noetherianSpace_of_isProper (f := f)

/-- `Z(cσ) = Z(σ)` for `c ≠ 0` (units do not change zero schemes). -/
theorem locus_smul (V : LinSys f L) (σ : V) {c : k} (hc : c ≠ 0) : locus (c • σ) = locus σ := by
  exact Misc.locus_smul V σ hc

/-- **Node N5a.** -/
theorem isClosed_singleton_of_mem_locus_inter [IsIntegral X] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (hrank : Module.finrank k V = 3) (σ σ' : V)
    (hind : LinearIndependent k ![σ, σ']) {x : X} (hx : x ∈ locus σ ∩ locus σ') :
    IsClosed ({x} : Set X) := by
  exact N5a.isClosed_singleton_of_mem_locus_inter hL V hV hrank σ σ' hind hx

/-- **Node N5b.** -/
theorem exists_not_isClosed_of_isMaximalIrreducible_locus [IsIntegral X] [IsProper f]
    [IsAlgClosed k] (hdim : topologicalKrullDim X = 2) (σ : Γ(L, ⊤))
    (hσ : genericPoint X ∉ zeroLocus L σ) (C : Set X) (hCsub : C ⊆ zeroLocus L σ)
    (hCirr : IsIrreducible C)
    (hCmax : ∀ C' : Set X, C ⊆ C' → C' ⊆ zeroLocus L σ → IsIrreducible C' → C' = C) :
    ∃ x ∈ C, ¬ IsClosed ({x} : Set X) := by
  exact Krull.exists_not_isClosed (f := f) hdim σ C hCsub hCirr hCmax

/-- **Node N5c.** -/
theorem finiteDimensional_adjoin [IsIntegral X] [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim X = 2) :
    letI := KLOS.functionFieldAlgebra f
    ∀ x y : X.functionField, AlgebraicIndependent k ![x, y] →
      FiniteDimensional (IntermediateField.adjoin k {x, y}) X.functionField := by
  letI := KLOS.functionFieldAlgebra f
  intro x y hxy
  exact Fin2.finiteDimensional_adjoin_of_fg (Chart.exists_finset_adjoin_eq_top (f := f)) hxy
    (Chart.trdeg_functionField (f := f) hdim).le

/-- A transcendental `τ ∈ F` gives a `k(T)`-algebra structure on `F` with `T ↦ τ`
(Mathlib: `RatFunc.algEquivOfTranscendental`). -/
theorem exists_ratFunc_algebra {F : Type u} [Field F] [Algebra k F] (τ : F)
    (hτ : Transcendental k τ) :
    ∃ (_ : Algebra (RatFunc k) F) (_ : IsScalarTower k (RatFunc k) F),
      algebraMap (RatFunc k) F RatFunc.X = τ :=
  GField.exists_ratFunc_algebra τ hτ

/-- `(y - b)/(x - a)` is transcendental when `x, y` are algebraically independent. -/
theorem transcendental_pencil {F : Type u} [Field F] [Algebra k F] {x y : F}
    (hxy : AlgebraicIndependent k ![x, y]) (a b : k) :
    Transcendental k ((y - algebraMap k F b) / (x - algebraMap k F a)) :=
  GField.transcendental_div (GField.indep_sub hxy a b)

end KLOS.Bertini.Jouanolou

end
