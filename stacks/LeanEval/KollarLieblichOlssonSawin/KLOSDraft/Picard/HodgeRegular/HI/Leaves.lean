module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Duality
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Positivity
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.DualizingInvertible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.Wiring

set_option maxSynthPendingDepth 3

/-!
# Hodge index for regular surfaces: proved leaves of cluster `HI`

Setting: `Y` an integral noetherian proper `k`-scheme of dimension `2`.

* `isInvertible_dualizingModule` + `h2_eq_h0_dualizing`: Serre duality in usable form on a regular
  (hence Gorenstein) proper surface, `h²(M) = h⁰(ω ⊗ M⁻¹)` with `ω` invertible
  (Stacks `Duality/ProperOverField/SerreDualityLocallyFree.lean`, Tag 0FW0).
* `nonempty_iso_unit_of_section`: a nonzero section of `M` with `(A·M) = 0`, `A` ample ⇒ `M ≅ 𝒪`.
* `bounded_h0_of_degree`: `h⁰(M)` is bounded in terms of the `A`-degree of `M`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HI

variable {k : Type u} [Field k] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}

/-- **Leaf (2a).** On a regular proper surface the dualizing module `ω_Y` is invertible
(regular ⇒ Gorenstein ⇒ `ω` invertible, Stacks `Duality/GorensteinSchemes/DualizingInvertible`). -/
theorem isInvertible_dualizingModule [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2) :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (Stacks.Duality.dualizingModule g) :=
  isInvertible_dualizingModule_of_gorenstein g (isGorenstein_of_isRegular Y hreg)
    equidimensional_of_integral 2 (by rw [hdim]; rfl)

/-- **Leaf (2b), Serre duality** `h²(D^{⊗n}) = h⁰(ω ⊗ (D^{⊗ n})^∨)`. -/
theorem h2_eq_h0_dualizing [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2)
    (ω : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 ω]
    (hω : ω = Stacks.Duality.dualizingModule g)
    (D : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] (n : ℤ) :
    hh g (tw D n) 2 = hh g (Stacks.Duality.tensorModule ω (Stacks.Duality.dualModule (tw D n))) 0 :=
  h2_eq_h0_dualizing' hreg hdim ω hω D n

/-- **Leaf (3).** `A` ample, `M` invertible with `(A·M) = 0` and a nonzero global section
⇒ `(M·M) = 0`. (The section gives an effective Cartier divisor `Z` with `𝒪(Z) = M`; either
`dim Z = 1` and `(A·M) = (A·Z) > 0`, or `dim Z < 1` and `(M·M) = (M·Z) = 0`; Tags 0BEU, 0BEV, 0BES.) -/
theorem intersect2_self_eq_zero_of_h0_pos [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y = 2) (A M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    (hA : Scheme.Modules.IsAmple Y A) (hAM : intersect2 g hdim.le A M = 0)
    (hsec : 0 < hh g M 0) : intersect2 g hdim.le M M = 0 := by
  have : Nontrivial (cohomologyOverField k g M 0) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Module.finrank k (cohomologyOverField k g M 0) = 0 := Module.finrank_zero_of_subsingleton
    exact absurd hsec (by unfold hh; omega)
  obtain ⟨a, ha⟩ := exists_ne (0 : cohomologyOverField k g M 0)
  refine intersect2_self_eq_zero_of_section g hdim A M hA hAM
    ((cohomologyOverFieldZeroIsoSections k g M).hom a) fun h0 => ha ?_
  have h1 := (ConcreteCategory.injective_of_mono_of_preservesPullback
    (cohomologyOverFieldZeroIsoSections k g M).hom)
  exact h1 (h0.trans ((cohomologyOverFieldZeroIsoSections k g M).hom.hom.map_zero).symm)

/-- **Leaf (4).** For `A` ample, `h⁰(M)` is bounded in terms of `e = (A·M)`: induct on the degree
using a general curve `C ∈ |A^m|` (`h⁰(M) ≤ h⁰(M(-C)) + h⁰(M|_C)`, and `h⁰` of a degree `d`
line bundle on a projective curve is `≤ d + const`). -/
theorem bounded_h0_of_degree [CharZero k] [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2) (A : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple Y A) (e : ℤ) :
    ∃ B : ℕ, ∀ (M : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M],
      intersect2 g hdim.le A M = e → hh g M 0 ≤ B :=
  bounded_h0_of_degree' hreg hdim A hA e

end KLOS.HI

end
