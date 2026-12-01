module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3bBCDDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3bBCDPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Topo

set_option maxSynthPendingDepth 3

/-!
# Steps B, C, D of `badLocus_isConstructible`

Notation: `Y = Spec B`, `𝒥_B = restrictGrpObj B 𝒥`, `S = 𝒥_B ×_Y 𝒥_B`, `T_S = T_B ×_Y S`,
`N = g₁^*PB - g₂^*PB ∈ Pic T_S` (`gᵢ : T_S → T_B ×_Y 𝒥_B` via the i-th projection of `S`).

* (B) `N` has degree `0` on every fibre of `T_S → S`;
* (C) the bad locus is the image in `Spec B` of `Z ∖ Δ`, `Z = {s | N|_{T_s} = 0}` (closed by leaf A),
  `Δ` the diagonal;
* (D) Chevalley.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Topology
  Stacks.SheafOfModules KLOS.Neron.Spec

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.BCD

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec.G

section Setup

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
  {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)

/-- `Z` is closed (leaf A). -/
theorem isClosed_Zloc (h : GSetting k Cb U T cb j π) [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] :
    IsClosed (Zloc P) := by
  haveI := SS_locallyNoetherian P
  obtain ⟨h1, h2, h3⟩ := fS_hyps P h
  exact KLOS.Neron.Spec.G.R2.Geom.isClosed_trivialLocus (fS P) h1 h2 h3 (Nb P) (Nb_deg P h)

theorem isConstructible_Z_diff_D (h : GSetting k Cb U T cb j π) [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] :
    IsConstructible (Zloc P \ Dloc P) := by
  haveI := SS_noetherianSpace P
  exact (isConstructible_of_isClosed (isClosed_Zloc P h)).sdiff
    (isConstructible_of_isClosed (isClosed_Dloc P))

/-- **(D)** Chevalley. -/
theorem isConstructible_badLocusAux (h : GSetting k Cb U T cb j π) [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] : IsConstructible (badLocusAux P) := by
  rw [badLocusAux_eq P h]
  exact (sY P).isConstructible_image (isConstructible_Z_diff_D P h)


end Setup

end KLOS.Neron.Spec.G.R2.BCD

end
