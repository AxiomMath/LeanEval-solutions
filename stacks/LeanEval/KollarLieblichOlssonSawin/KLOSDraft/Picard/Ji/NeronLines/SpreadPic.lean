module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Gen
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.SpreadPicAux2

set_option maxSynthPendingDepth 3

/-!
# Spreading out (leaves of leaves B and C)

* `exists_spread`: a `K`-point of the generic line of `U₀ ⊆ 𝔸¹_R` is a section over an open of
  `Spec R` (`K = Frac R`).
* `exists_open_pic_vanish`: a line bundle on `T'` that is trivial on the generic fibre over
  `Spec R` is trivial over `q⁻¹ D(h)` for some `h ≠ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Ji

/-- A line bundle trivial on the generic fibre is trivial over some `q⁻¹ D(h)`. -/
theorem exists_open_pic_vanish (R : Type u) [CommRing R] [IsDomain R] {T' T1 : Scheme.{u}}
    (q : T' ⟶ Spec (CommRingCat.of R)) [QuasiCompact q] [QuasiSeparated q]
    (ρ' : T1 ⟶ T') (q1 : T1 ⟶ Spec (CommRingCat.of (FractionRing R)))
    (sq : IsPullback ρ' q1 q (specGen R)) (x : T'.picardGroup)
    (hx : pullbackPicardHom ρ' x = 0) :
    ∃ h : R, h ≠ 0 ∧
      pullbackPicardHom (q ⁻¹ᵁ (PrimeSpectrum.basicOpen h : (Spec (CommRingCat.of R)).Opens)).ι x
        = 0 := by
  obtain ⟨j, hj⟩ := SpreadPic.exists_stage_pic_vanish q ρ' q1 sq x hx
  exact ⟨j.val, j.ne, SpreadPic.pic_vanish_of_stage q hj⟩

end KLOS.Ji

end
