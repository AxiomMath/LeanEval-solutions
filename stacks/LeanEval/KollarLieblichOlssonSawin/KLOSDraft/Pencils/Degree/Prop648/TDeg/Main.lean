module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.Cover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.CofLemmas

set_option maxSynthPendingDepth 3

/-!
# `exists_invertible_tDeg` (book 6.2.6 + bridge), proof from `TDeg/Facts.lean`

`L = 𝒪(m Δ)` for the fibre divisor `Δ` of a vertical prime divisor of the non-composite pencil
field `F` of `𝒟`, `m` such that `m Δ` is locally principal.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

theorem exists_invertible_tDeg_main (hX : NPVar X k f)
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      (∀ c : X, IsCurvePt c → Disjoint (closure {c}) B → 0 ≤ cycleDegree k f L c) ∧
      ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
        (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞) := by
  haveI := isNormal_of_isNormalScheme hX.normal
  obtain ⟨F, hFtr, hFc, h𝒟, hfib⟩ := hQ
  have hF : PencilField.IsPencil f F := hFtr
  obtain ⟨y, hy, hyQ⟩ := exists_good_vertical F h𝒟 (HP647.IsTPencilWith.infinite hX hB) hfib
  obtain ⟨m, hm, hloc⟩ := exists_isLocPrincipal_multiple hX F hF hy hyQ
  haveI := OD_isInvertibleModule hloc
  exact ⟨OD (m • fDiv f F y), inferInstance, cycleDegree_OD_nonneg hX F hF hFc 𝒟 h𝒟 B hB hy m hm hloc,
    tDeg_proportional hX F hF hFc 𝒟 h𝒟 B hB hy m hm hloc⟩

end KLOS.P648.TDeg

end
