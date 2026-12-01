module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3bBCDDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3bBCDPts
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

universe u

namespace KLOS.Neron.Spec.R2.BCD

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec

section Setup

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
  {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)

/-- `Z` is closed (leaf A). -/
theorem isClosed_Zloc (h : Setting k U T j π) [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] :
    IsClosed (Zloc P) := by
  haveI := SS_locallyNoetherian P
  obtain ⟨h1, h2, h3⟩ := fS_hyps P h
  exact Geom.isClosed_trivialLocus (fS P) h1 h2 h3 (Nb P) (Nb_deg P h)

theorem isConstructible_Z_diff_D (h : Setting k U T j π) [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] :
    IsConstructible (Zloc P \ Dloc P) := by
  haveI := SS_noetherianSpace P
  exact (isConstructible_of_isClosed (isClosed_Zloc P h)).sdiff
    (isConstructible_of_isClosed (isClosed_Dloc P))

/-- **(D)** Chevalley. -/
theorem isConstructible_badLocusAux (h : Setting k U T j π) [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] : IsConstructible (badLocusAux P) := by
  rw [badLocusAux_eq P h]
  exact (sY P).isConstructible_image (isConstructible_Z_diff_D P h)


end Setup

end KLOS.Neron.Spec.R2.BCD

end
