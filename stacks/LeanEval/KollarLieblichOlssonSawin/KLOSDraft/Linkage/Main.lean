module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Hilbertian
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Interface
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.PencilTransport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.HPCof

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Linkage: |X| determines an ample degree function when `dim X > 1 + r` (book 8.9.12)

`r ∈ {1, 2}` is *admissible* (book-notes/ch8.md §0.2, replacing `BH(k)`): `r = 2` always,
`r = 1` when both fields are Hilbertian. Under `dim X > 1 + r`, Theorem 8.1.2 (|X| determines
`~sa`), 8.9.10 (numerical equivalence of ample prime divisors), 8.9.11 (algebraic t-pencils
linearly similar to `H`) and 8.9.12 (via 6.4.11) give `φ`-compatible ample degree functions.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

theorem exists_degreeCompatible_of_admissible {X Y : Scheme.{u}} {k l : Type u} [Field k]
    [Field l] {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of l)} (hX : NPVar X k f)
    (hY : NPVar Y l g) [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [IsProper f] [IsProper g] (r : ℕ)
    (hr : r = 2 ∨ (r = 1 ∧ IsHilbertian k ∧ IsHilbertian l))
    (d : ℕ) (hrd : r + 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) :
    ∃ (LX : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 LX)
      (LY : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 LY),
      Scheme.Modules.IsAmple X LX ∧ Scheme.Modules.IsAmple Y LY ∧
      DegreeCompatible f g d φ LX LY := by
  have hadm : Admissible r k l := by
    rcases hr with h | ⟨h, hk, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, hk, hl⟩
  have hd1 : 1 ≤ d := by omega
  obtain ⟨H, hH⟩ := exists_ample_prime hX d hd1 hdX
  obtain ⟨hcomp, hcompl, -⟩ := hpLin_good hX d hd1 hdX hH
  exact degreeCompatible_of_pencilFamily hX hY d hd1 hdX φ (HPLin f H)
    ⟨hcomp, hcompl⟩ (fun 𝒟 h𝒟 => HP.cof (HPLin.mem_HP hX h𝒟).1)
    (fun 𝒟 h𝒟 => hpLin_transport_cof hX hY d (by have := hadm.one_le; omega) hdX φ hH h𝒟
      (hpFamily_transport hX hY hadm d hrd hdX φ hH h𝒟))


end KLOS

end
