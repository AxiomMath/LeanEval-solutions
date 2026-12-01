module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Kleiman
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.Fin
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.Big
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologicalCriterion

set_option maxSynthPendingDepth 3

/-!
# Nakai–Moishezon (book 6.4.8, `isAmple_of_cycleDegree_pos`): the two integral-case steps

Lazarsfeld, *Positivity I*, Thm 1.3.1.  For `Y` an integral projective `k`-scheme of dimension
`n ≥ 1` and `L` invertible such that `L` is ample on every closed subscheme of dimension `< n`:

* `exists_nonzero_section_tensorPower`: if `(L^n·Y) > 0` then `L^m` has a nonzero section for some
  `m ≥ 1`.  (Write `L = 𝒪(A - B)` with `A, B` effective Cartier; from
  `0 → L^m(-A) → L^m → L^m|_A → 0` and `0 → L^{m-1}(-B) → L^{m-1} → L^{m-1}|_B → 0`, Serre
  vanishing on `A, B` and `L^m(-A) ≅ L^{m-1}(-B)`, get `h^i(L^m) = h^i(L^{m-1})` for `i ≥ 2`,
  `m ≫ 0`; asymptotic Riemann–Roch gives `χ(L^m) ≥ c m^n`, hence `h^0(L^m) > 0`.)
* `isAmple_of_section_zeroScheme`: if `s ≠ 0` is a section of `L^m`, `L` is ample on its zero
  scheme and `L` is positive on all curves of `Y`, then `L` is ample.  (`H^0(L^{pm}) → H^0(D,
  L^{pm}|_D)` is onto for `p ≫ 0` since `h^1(L^{pm})` is eventually constant, so `L^{pm}` is
  globally generated, gives `φ : Y → ℙ^N`, no curve is contracted so `φ` is finite and
  `L^{pm} = φ^*𝒪(1)` is ample.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.P648.NM

variable {k : Type u} [Field k]

/-- **EXTERNAL (Lazarsfeld 1.3.1, bigness step).** -/
theorem exists_nonzero_section_tensorPower {Y : Scheme.{u}} [IsIntegral Y] {g : Y ⟶ Spec (.of k)}
    [IsProper g] (hY : ∃ (A : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A),
      Scheme.Modules.IsAmple Y A)
    (n : ℕ) (hn : 1 ≤ n) (hdim : topologicalKrullDim Y = (n : WithBot ℕ∞)) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hind : ∀ {V : Scheme.{u}} (j : V ⟶ Y) [IsClosedImmersion j],
      topologicalKrullDim V < (n : WithBot ℕ∞) → Scheme.Modules.IsAmple V ((Scheme.Modules.pullback j).obj L))
    (hpos : 0 < intersectionNumber k g (𝟙 Y) n hdim.le (fun _ => L)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ s : Γ(tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ), ⊤), s ≠ 0 :=
  exists_nonzero_section_tensorPower_aux hY n hn hdim L hind hpos

/-- **EXTERNAL (Lazarsfeld 1.3.1, finishing step).** -/
theorem isAmple_of_section_zeroScheme {Y : Scheme.{u}} [IsIntegral Y] {g : Y ⟶ Spec (.of k)}
    [IsProper g] (hY : ∃ (A : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A),
      Scheme.Modules.IsAmple Y A)
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hcurve : ∀ {C : Scheme.{u}} (j : C ⟶ Y) [IsClosedImmersion j] [IsIntegral C]
      (hC : topologicalKrullDim C = ((1 : ℕ) : WithBot ℕ∞)),
      0 < intersectionNumber k g j 1 hC.le (fun _ => L))
    (m : ℕ) (hm : 1 ≤ m)
    (s : Γ(tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ), ⊤)) (hs : s ≠ 0)
    (hD : Scheme.Modules.IsAmple (Stacks.Chow.zeroSchemeOfSection Y
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s).subscheme
        ((Scheme.Modules.pullback (Stacks.Chow.zeroSchemeOfSection Y
          (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s).subschemeι).obj L)) :
    Scheme.Modules.IsAmple Y L :=
  isAmple_of_section_zeroScheme_aux hY L hcurve m hm s hs hD

end KLOS.P648.NM

end
