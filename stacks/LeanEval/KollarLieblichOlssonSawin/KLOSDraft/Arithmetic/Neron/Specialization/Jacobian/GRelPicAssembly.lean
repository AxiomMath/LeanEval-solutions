module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GFieldAJBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Main

set_option maxSynthPendingDepth 3

/-!
# Assembly of `exists_modelAJ` from the R2 leaves (`GSetting` version)

Assembles step (E1) `exists_modelAJ` for the general base `GSetting`: spread the generic
Abel–Jacobi datum `G : CurveAJ` of the generic fibre to an abelian scheme over a localization of the
chart ring, produce the Poincaré data, apply the dense-open isomorphism and Galois-invariance leaves
and conclude with `L6.modelAJ_of_poincare_impl_explicit`, bypassing the earlier leaves
(a1), (a2), (b), (c).

## Main results
* `KLOS.Neron.Spec.G.R2.GenericIso.restrictLoc` : restriction of a generic identification along a
  further localization.
* `KLOS.Neron.Spec.G.R2.exists_modelAJ_R2_of_curveAJ` : (E1) for a given generic datum `G`, with
  the new chart ring receiving an injective map from the old one.
* `KLOS.Neron.Spec.G.R2.exists_modelAJ_R2` : (E1) `exists_modelAJ` for `GSetting` in characteristic
  zero; used in `GRelPicR2` and `GRelPicL3a`.

## References
* [Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*], Lang–Néron descent (see `BLUEPRINT-LangNeron.md`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg restrictPts_map)

namespace KLOS.Neron.Spec.G.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

section Restrict

variable {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']

/-- Restriction of the generic identification along a further localization `Ab' → Ab''`. -/
def GenericIso.restrictLoc {c : Chart p Ab} {G : CurveAJ (baseFibreπ c π (algebraMap Ab (FractionRing Ab)))}
    {g : Ab →+* Ab'} {𝒥 : Over (Spec (CommRingCat.of Ab'))} [GrpObj 𝒥]
    (E : GenericIso c π G g 𝒥) {Ab'' : Type u} [CommRing Ab''] [Algebra Ab' Ab''] :
    GenericIso c π G ((algebraMap Ab' Ab'').comp g) (restrictGrpObj Ab'' 𝒥) where
  e := fun {L} _ ψ'' φ h =>
    (restrictPts 𝒥 ψ'').trans (E.e (ψ''.comp (algebraMap Ab' Ab'')) φ
      (by rw [h, RingHom.comp_assoc]))
  natural := by
    intro L L' _ _ ρ ψ' φ hφ ψ'' φ'' hφ'' h h' w
    simp only [MulEquiv.trans_apply]
    rw [restrictPts_map 𝒥 ρ h w]
    exact E.natural ρ _ φ _ _ _ _ (by rw [← RingHom.comp_assoc, h]) h' _

end Restrict

/-- **(E1) `exists_modelAJ`, for a given generic Abel–Jacobi datum `G`.** -/
theorem exists_modelAJ_R2_of_curveAJ [CharZero k] (h : GSetting k Cb U T cb j π)
    {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] (c : Chart (j ≫ cb) Ab)
    (G : CurveAJ (baseFibreπ c π (algebraMap Ab (FractionRing Ab)))) :
    ∃ (Ab'' : Type u) (_ : CommRing Ab'') (_ : Algebra k Ab'') (_ : IsGBase k Ab'')
      (c'' : Chart (j ≫ cb) Ab'') (g : Ab →+* Ab'') (_ : Function.Injective g)
      (_ : c''.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
      (J : Over (Spec (CommRingCat.of Ab''))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J), Nonempty (ModelAJ c'' π J) ∧
        Nonempty (GenericIso c π G g J) := by
  obtain ⟨Ab', _, _, _, c', g, hg, hc, 𝒥, i1, i2, i3, ⟨E⟩⟩ := exists_spread_away c G
  obtain ⟨P⟩ := exists_poincareData h c G c' g hg hc 𝒥 E
  obtain ⟨s, hs, H3⟩ := poincare_dense_open_iso h P
  obtain ⟨s', hs', H4⟩ := poincare_galois_invariance h P
  obtain ⟨Ab'', _, _, _, _, hinj, c'', hι, ⟨M⟩⟩ :=
    L6.modelAJ_of_poincare_impl_explicit h P s hs H3 s' hs' H4
  refine ⟨Ab'', inferInstance, inferInstance, inferInstance, c'',
    (algebraMap Ab' Ab'').comp g, hinj.comp hg, ?_, restrictGrpObj Ab'' 𝒥, inferInstance,
    KLOS.Neron.Spec.R2.L6.Ab.pullback_isCommMonObj (specAlg _ _) 𝒥,
    KLOS.Neron.Spec.R2.L6.Ab.isAbelianScheme_pullback (specAlg _ _) 𝒥, ⟨M⟩, ⟨GenericIso.restrictLoc E⟩⟩
  rw [hι, hc, ← Category.assoc, ← Spec.map_comp]; rfl

/-- **(E1) `exists_modelAJ`, proved from the R2 leaves** (bypassing (a1), (a2), (b), (c)). -/
theorem exists_modelAJ_R2 [CharZero k] (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab]
    [Algebra k Ab] [IsGBase k Ab] (c : Chart (j ≫ cb) Ab) :
    ∃ (Ab' : Type u) (_ : CommRing Ab') (_ : Algebra k Ab') (_ : IsGBase k Ab')
      (c' : Chart (j ≫ cb) Ab') (J : Over (Spec (CommRingCat.of Ab'))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J), Nonempty (ModelAJ c' π J) := by
  obtain ⟨h1, h2, h3⟩ := baseFibre_hyps_bridge h (Spec.map (CommRingCat.ofHom
    (algebraMap Ab (FractionRing Ab))) ≫ c.ι)
  haveI : CharZero (FractionRing Ab) :=
    charZero_of_injective_ringHom (f := (algebraMap Ab (FractionRing Ab)).comp
      (algebraMap k Ab)) (RingHom.injective _)
  obtain ⟨G⟩ := KLOS.Neron.Spec.exists_curveAJ _ h1 h2 h3
  obtain ⟨Ab', _, _, _, c', _, _, _, J, _, i2, i3, ⟨M⟩, _⟩ := exists_modelAJ_R2_of_curveAJ h c G
  exact ⟨Ab', inferInstance, inferInstance, inferInstance, c', J, inferInstance, i2, i3, ⟨M⟩⟩

end KLOS.Neron.Spec.G.R2

end
