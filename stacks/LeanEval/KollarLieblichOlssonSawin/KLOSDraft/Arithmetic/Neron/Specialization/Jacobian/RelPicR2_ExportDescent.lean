module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_ExportUniq

set_option maxSynthPendingDepth 3

/-!
# Descent of a rigidified line bundle along an fppf cover of the base

Setting-free: `p : X ⟶ S` with `𝒪_S ≅ p_*𝒪_X` universally and a section `s`; `q : S' ⟶ S` an fppf
cover.  A line bundle `N'` on `X ×_S S'` which is rigidified along `s` and satisfies the cocycle
condition on `X ×_S S' ×_S S'` is `q^*N` for a line bundle `N` on `X`.

Proof: the class of `N'` in the fppf sheaf `Pic_{X/S}(S')` is compatible, so descends to `Pic_{X/S}(S)`;
it lifts to `Pic X` (Tag 0B9N); by middle exactness (0B9M) `N'` and `q^*N` differ by a pullback from
`S'`, which is killed by the rigidification.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules Stacks.PicardFunctor

universe u

namespace KLOS.Neron.Spec.R2.Export

variable {X S S' : Scheme.{u}} (p : X ⟶ S) (q : S' ⟶ S)

/-- `X_Y ⟶ X_{S'}` induced by `a : Y ⟶ S'` over `c = a ≫ q`. -/
def baseMap {Y : Scheme.{u}} (c : Y ⟶ S) (a : Y ⟶ S') (ha : a ≫ q = c) :
    pullback p c ⟶ pullback p q :=
  pullback.map p c p q (𝟙 X) a (𝟙 S) (by simp) (by simpa using ha.symm)

/-- The rigidification section `S' ⟶ X ×_S S'`. -/
def rigidSec (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) : S' ⟶ pullback p q :=
  pullback.lift (q ≫ s) (𝟙 S') (by simp [hs])


section Site

variable (B : BigFppfSite.{u}) (hX : B.Contains X) (hS : B.Contains S) (hS' : B.Contains S')
  (f : B.obj hX ⟶ B.obj hS) (σ : S ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 S)

/-- The test scheme `S'` over `S`. -/
abbrev Tq (B : BigFppfSite.{u}) {S S' : Scheme.{u}} (hS : B.Contains S) (hS' : B.Contains S')
    (q : S' ⟶ S) : BigFppfOver B S hS :=
  Over.mk (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS)

/-- The structure test scheme `S` over `S`. -/
abbrev T0 (B : BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S) : BigFppfOver B S hS :=
  Over.mk (𝟙 (B.obj hS))

/-- The covering morphism `S' ⟶ S` of test schemes. -/
abbrev g0 (B : BigFppfSite.{u}) {S S' : Scheme.{u}} (hS : B.Contains S) (hS' : B.Contains S')
    (q : S' ⟶ S) : Tq B hS hS' q ⟶ T0 B hS :=
  Over.homMk (ObjectProperty.homMk q : B.obj hS' ⟶ B.obj hS)

theorem sieve0_mem_topology (T : BigFppfOver B S hS)
    (E : PreZeroHypercover.{u + 1} T) (hE : BigFppfOver.IsCovering B S hS ⟨T, E⟩) :
    E.sieve₀ ∈ BigFppfOver.topology B S hS T := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact Precoverage.generate_mem_toGrothendieck ⟨E.map (BigFppfOver.forget B S hS), rfl, hE⟩

theorem exists_descent_site [Flat q] [LocallyOfFinitePresentation q] [Surjective q]
    (hOiso : ∀ U : BigFppfOver B S hS, IsIso (baseChangeProj B hX hS f U).toLRSHom.toHom.c)
    (c : picardAt B hX hS f (Tq B hS hS' q))
    (hc : Stacks.Picard.schemePullbackClass (baseChangeSection B hX hS f σ hσ (Tq B hS hS' q)) c = 0)
    (hcompat : ∀ (Z : BigFppfOver B S hS) (g₁ g₂ : Z ⟶ Tq B hS hS' q),
      g₁ ≫ g0 B hS hS' q = g₂ ≫ g0 B hS hS' q →
      Stacks.Picard.schemePullbackClass (baseChangeMap B hX hS f g₁) c =
        Stacks.Picard.schemePullbackClass (baseChangeMap B hX hS f g₂) c) :
    ∃ P : picardAt B hX hS f (T0 B hS),
      Stacks.Picard.schemePullbackClass (baseChangeMap B hX hS f (g0 B hS hS' q)) P = c := by
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_picardFunctor B hX hS f)
  obtain ⟨E, hE, hEf⟩ := exists_selected_cover B hS hS' q
  have hcov : Sieve.ofArrows (fun _ : PUnit.{1} => Tq B hS hS' q) (fun _ => g0 B hS hS' q) ∈
      BigFppfOver.topology B S hS (T0 B hS) := by
    refine GrothendieckTopology.superset_covering _ ?_ (sieve0_mem_topology B hS _ E hE)
    intro Z h hh
    obtain ⟨W, a, b, ⟨i⟩, rfl⟩ := hh
    obtain ⟨hl, hf⟩ := hEf i
    have hw : eqToHom hl ≫ (Tq B hS hS' q).hom = (E.X i).hom := by
      have := Over.w (E.f i)
      simp only [Over.mk_hom, Category.comp_id] at this
      rw [← this, hf]; rfl
    have hfac : E.f i = (Over.homMk (eqToHom hl) hw : E.X i ⟶ Tq B hS hS' q) ≫ g0 B hS hS' q := by
      apply Over.OverMorphism.ext
      simpa using hf
    refine Sieve.downward_closed _ ?_ a
    exact ⟨Tq B hS hS' q, Over.homMk (eqToHom hl) hw, g0 B hS hS' q,
      Presieve.ofArrows.mk PUnit.unit, hfac.symm⟩
  have hsf := (Presieve.isSheafFor_iff_generate _).2 (hsh _ hcov)
  rw [Presieve.isSheafFor_arrows_iff] at hsf
  obtain ⟨t, ht, -⟩ := hsf (fun _ => toPicardFunctorHom B hX hS f (Tq B hS hS' q) c) (by
    intro i j Z g₁ g₂ hg
    have n1 := toPicardFunctor_app_naturality B hX hS f g₁ c
    have n2 := toPicardFunctor_app_naturality B hX hS f g₂ c
    exact n1.symm.trans ((congrArg (toPicardFunctorHom B hX hS f Z) (hcompat Z g₁ g₂ hg)).trans n2))
  obtain ⟨N0, hN0⟩ := surjective_toPicardFunctorHom B hX hS f σ hσ hOiso (T0 B hS) t
  refine ⟨normalizedClass B hX hS f σ hσ (T0 B hS) N0, ?_⟩
  have hP0 := schemePullbackClass_baseChangeSection_normalizedClass B hX hS f σ hσ (T0 B hS) N0
  refine eq_of_schemePullbackClass_baseChangeSection_eq_zero B hX hS f σ hσ hOiso
    (Tq B hS hS' q) _ c ?_ hc ?_
  · rw [schemePullbackClass_baseChangeSection_natural B hX hS f σ hσ (g0 B hS hS' q), hP0]
    exact map_zero (Stacks.Picard.schemePullbackClassHom _)
  · have e1 := toPicardFunctor_app_naturality B hX hS f (g0 B hS hS' q)
      (normalizedClass B hX hS f σ hσ (T0 B hS) N0)
    have e2 := toPicardFunctorHom_normalizedClass B hX hS f σ hσ (T0 B hS) N0
    have e3 := ht PUnit.unit
    refine e1.trans ?_
    have e4 : toPicardFunctorHom B hX hS f (T0 B hS) (normalizedClass B hX hS f σ hσ (T0 B hS) N0) = t :=
      e2.trans hN0
    exact (congrArg (fun y => (picardFunctor B hX hS f).map (g0 B hS hS' q).op y) e4).trans e3

end Site

/-- **Descent of a rigidified line bundle.** -/
theorem exists_pullbackPicard_of_descent (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    [Flat q] [LocallyOfFinitePresentation q] [Surjective q]
    (hO : ∀ {T : Scheme.{u}} (g : T ⟶ S), IsIso (pullback.snd p g).toLRSHom.toHom.c)
    (N' : (pullback p q).picardGroup)
    (hrig : pullbackPicardHom (rigidSec p q s hs) N' = 0)
    (hcocycle : ∀ {Y : Scheme.{u}} (c : Y ⟶ S) (a b : Y ⟶ S') (ha : a ≫ q = c) (hb : b ≫ q = c),
      pullbackPicardHom (baseMap p q c a ha) N' = pullbackPicardHom (baseMap p q c b hb) N') :
    ∃ N : X.picardGroup, pullbackPicardHom (pullback.fst p q) N = N' := by
  have : Small.{u} ({X, S, S'} : Set Scheme.{u}) := inferInstance
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing ({X, S, S'} : Set Scheme.{u})
  have hX : B.Contains X := hB _ (by simp)
  have hS : B.Contains S := hB _ (by simp)
  have hS' : B.Contains S' := hB _ (by simp)
  obtain ⟨f, rfl⟩ : ∃ f : B.obj hX ⟶ B.obj hS, B.inclusion.map f = p :=
    ⟨B.inclusion.preimage p, B.inclusion.map_preimage _⟩
  have hOiso : ∀ U : BigFppfOver B S hS, IsIso (baseChangeProj B hX hS f U).toLRSHom.toHom.c :=
    fun U => hO (B.inclusion.map U.hom)
  have hbridge : ∀ {Y Z : Scheme.{u}} (φ : Y ⟶ Z) (x : Z.picardGroup),
      pullbackPicardHom φ x = Stacks.Picard.schemePullbackClass φ x := by
    intro Y Z φ x
    obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq Z.presheaf Z.ringCatIsSheaf x
    refine (pullbackPicardHom_picardClass φ L hL).trans ?_
    exact (Stacks.Picard.pullbackClass_classOf φ.toLRSHom.toShHom L hL).symm
  have hsec : baseChangeSection B hX hS f s hs (Tq B hS hS' q) = rigidSec _ _ s hs := by
    refine pullback.hom_ext ?_ ?_
    · rw [baseChangeSection_comp_fst]; exact (pullback.lift_fst _ _ _).symm
    · rw [baseChangeSection_comp_snd]; exact (pullback.lift_snd _ _ _).symm
  obtain ⟨P, hP⟩ := exists_descent_site q B hX hS hS' f s hs hOiso N' (by
      rw [hsec, ← hbridge]; exact hrig) (by
      intro Z g₁ g₂ hg
      rw [← hbridge, ← hbridge]
      have w₁ : B.inclusion.map g₁.left ≫ q = B.inclusion.map Z.hom := by
        have := Over.w g₁
        simpa using congrArg B.inclusion.map this
      have w₂ : B.inclusion.map g₂.left ≫ q = B.inclusion.map Z.hom := by
        have := Over.w g₂
        simpa using congrArg B.inclusion.map this
      exact hcocycle (B.inclusion.map Z.hom) (B.inclusion.map g₁.left) (B.inclusion.map g₂.left) w₁ w₂)
  let e : baseChange B hX hS f (T0 B hS) ⟶ X := pullback.fst (B.inclusion.map f) (𝟙 S)
  haveI : IsIso e := inferInstance
  refine ⟨pullbackPicardHom (inv e) P, ?_⟩
  have hcomp : Stacks.PicardFunctor.baseChangeMap B hX hS f (g0 B hS hS' q) ≫ e =
      pullback.fst (B.inclusion.map f) q := by
    simp [Stacks.PicardFunctor.baseChangeMap, e]
    exact (pullback.lift_fst _ _ _).trans (by simp)
  have h3 : pullbackPicardHom e (pullbackPicardHom (inv e) P) = P := by
    rw [← pullbackPicardHom_comp_apply, IsIso.hom_inv_id, pullbackPicardHom_id]; rfl
  rw [← hcomp, pullbackPicardHom_comp_apply, h3, hbridge]
  exact hP

end KLOS.Neron.Spec.R2.Export

end
