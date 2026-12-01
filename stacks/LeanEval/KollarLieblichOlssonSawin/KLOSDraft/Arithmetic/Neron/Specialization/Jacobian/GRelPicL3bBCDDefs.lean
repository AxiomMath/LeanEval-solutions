module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L5
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3bGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDegreeConstancy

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

/-- The set of bad primes (same as `R2.badLocus`, which lives downstream). -/
def badLocusAux {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
    {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
    (P : PoincareData c' π 𝒥) : Set (PrimeSpectrum P.cov.B) :=
  {q | ∃ (L : Type u) (_ : Field L) (β : P.cov.B →+* L),
    RingHom.ker β = q.asIdeal ∧
      EssFT (β.comp (algebraMap (Ab') P.cov.B)) ∧
      ¬ Function.Injective (cls c' π 𝒥 P.PB β)}

/-- Geometrically connected fibres are stable under base change. -/
theorem geomConnectedFibres_baseChange {X S : Scheme.{u}} (f : X ⟶ S) (hc : GeomConnectedFibres f)
    {S' : Scheme.{u}} (g : S' ⟶ S) : GeomConnectedFibres (pullback.snd f g) := by
  intro L' _ y
  have P2 := IsPullback.of_hasPullback (pullback.snd f g) y
  have P3 := P2.paste_horiz (IsPullback.of_hasPullback f g)
  have h := hc L' (y ≫ g)
  have e := P3.isoPullback
  exact (e.hom.homeomorph.symm.surjective).connectedSpace e.hom.homeomorph.symm.continuous

section Setup

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
  {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)

/-- `𝒥_B` as a scheme over `Spec B`. -/
abbrev JB : Over (Spec (CommRingCat.of P.cov.B)) := restrictGrpObj P.cov.B 𝒥

/-- `S = 𝒥_B ×_{Spec B} 𝒥_B`. -/
abbrev SS : Scheme.{u} := pullback (JB P).hom (JB P).hom

/-- `S ⟶ Spec B`. -/
def sY : SS P ⟶ Spec (CommRingCat.of P.cov.B) := pullback.fst _ _ ≫ (JB P).hom

/-- `T_S = T_B ×_{Spec B} S`. -/
abbrev TS : Scheme.{u} :=
  pullback (relπ c' π (algebraMap (Ab') P.cov.B)) (sY P)

/-- `T_S ⟶ S`. -/
abbrev fS : TS P ⟶ SS P := pullback.snd _ _

/-- `T_S ⟶ T_B ×_B 𝒥_B` through the first factor. -/
def g1 : TS P ⟶ prodScheme c' π 𝒥 P.cov.B :=
  pullback.lift (pullback.fst _ _ : TS P ⟶ _) (pullback.snd _ _ ≫ pullback.fst _ _) (by
    rw [pullback.condition]; simp only [sY, Category.assoc]; rfl)

/-- `T_S ⟶ T_B ×_B 𝒥_B` through the second factor. -/
def g2 : TS P ⟶ prodScheme c' π 𝒥 P.cov.B :=
  pullback.lift (pullback.fst _ _ : TS P ⟶ _) (pullback.snd _ _ ≫ pullback.snd _ _) (by
    refine pullback.condition.trans ?_
    have e := pullback.condition (f := (JB P).hom) (g := (JB P).hom)
    simp only [sY, Category.assoc, e]; rfl)

/-- The line bundle `N = g₁^*PB ⊗ g₂^*PB⁻¹` on `T_S`. -/
def Nb : (TS P).picardGroup := pullbackPicardHom (g1 P) P.PB - pullbackPicardHom (g2 P) P.PB

/-- The trivial locus `Z ⊂ S` of `N`. -/
def Zloc : Set (SS P) := {s | pullbackPicardHom ((fS P).fiberι s) (Nb P) = 0}

/-- The diagonal `Δ ⊂ S`. -/
def Dloc : Set (SS P) := Set.range (pullback.diagonal (JB P).hom).base

/-- Hypotheses on the cover from the setting. -/
theorem fS_hyps (h : GSetting k Cb U T cb j π) :
    SmoothOfRelativeDimension 1 (fS P) ∧ IsProjectiveMorphism (fS P) ∧
      GeomConnectedFibres (fS P) := by
  haveI := h.smooth
  haveI : SmoothOfRelativeDimension 1 (relπ c' π (algebraMap (Ab') P.cov.B)) :=
    DegConst.smoothOfRelativeDimension_snd π _
  refine ⟨DegConst.smoothOfRelativeDimension_snd _ (sY P), ?_, ?_⟩
  · exact IsProjectiveMorphism.baseChange (IsProjectiveMorphism.baseChange h.projective _) _
  · exact geomConnectedFibres_baseChange _ (geomConnectedFibres_baseChange π h.connected _) _

theorem B_noetherian : IsNoetherianRing P.cov.B := by
  haveI : IsNoetherianRing (Ab') := Algebra.FiniteType.isNoetherianRing k Ab'
  haveI : IsNoetherianRing (Localization.Away P.cov.a) :=
    IsLocalization.isNoetherianRing (Submonoid.powers P.cov.a) _ inferInstance
  exact Algebra.FiniteType.isNoetherianRing (Localization.Away P.cov.a) P.cov.B

instance JB_lft [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] : LocallyOfFiniteType (JB P).hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd 𝒥.hom (specAlg _ _)))

/-- `S` is locally Noetherian. -/
theorem SS_locallyNoetherian [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] : IsLocallyNoetherian (SS P) := by
  haveI := B_noetherian P
  haveI : IsLocallyNoetherian (JB P).left := LocallyOfFiniteType.isLocallyNoetherian (JB P).hom
  infer_instance

/-- `Δ` is closed. -/
theorem isClosed_Dloc [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] : IsClosed (Dloc P) := by
  haveI : IsProper (JB P).hom := inferInstanceAs (IsProper (pullback.snd 𝒥.hom (specAlg _ _)))
  exact (pullback.diagonal (JB P).hom).isClosedEmbedding.isClosed_range


instance sY_lfp [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] : LocallyOfFinitePresentation (sY P) := by
  haveI : LocallyOfFinitePresentation (JB P).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd 𝒥.hom (specAlg _ _)))
  unfold sY; infer_instance

instance sY_flat [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] : Flat (sY P) := by
  haveI : Flat (JB P).hom := inferInstanceAs (Flat (pullback.snd 𝒥.hom (specAlg _ _)))
  unfold sY; infer_instance

instance sY_qc [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] : QuasiCompact (sY P) := by
  haveI : IsProper (JB P).hom := inferInstanceAs (IsProper (pullback.snd 𝒥.hom (specAlg _ _)))
  unfold sY; infer_instance

theorem isConstructible_of_isClosed {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {s : Set X} (hs : IsClosed s) : IsConstructible s := by
  rw [← isConstructible_compl]
  exact (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible hs.isOpen_compl

theorem SS_noetherianSpace [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] :
    TopologicalSpace.NoetherianSpace (SS P) := by
  haveI := B_noetherian P
  haveI := SS_locallyNoetherian P
  haveI : CompactSpace (SS P) := QuasiCompact.compactSpace_of_compactSpace (sY P)
  haveI : AlgebraicGeometry.IsNoetherian (SS P) := { }
  exact AlgebraicGeometry.IsNoetherian.noetherianSpace


end Setup

end KLOS.Neron.Spec.G.R2.BCD

end
