module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3cG1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3bBCDCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilGeneric

set_option maxSynthPendingDepth 3

/-!
# Export, clause (H3): the stage argument

A point of an abelian scheme `J` over `A'` with values in an arbitrary field `L` factors through a
field `L₀ ⊂ L` essentially of finite type over `A'` (the residue field of its image point).
Since `Pic(T_{L₀}) → Pic(T_L)` is injective (`injective_pullbackPicardHom_baseFibreMap`),
(H1), (H2) at `L₀` and additivity of `cls` give injectivity of `cls` at every `L`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.G.R2.Export

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec (PtsAt EssFT)

/-- A field point `b ∈ J(L)` of a scheme `J` locally of finite type over `Spec A` comes from a
field point over a subfield `L₀ ⊂ L` essentially of finite type over `A`. -/
theorem exists_factor_essFT {A : Type u} [CommRing A] (J : Over (Spec (CommRingCat.of A)))
    [GrpObj J] [LocallyOfFiniteType J.hom] {L : Type u} [Field L] (ψ : A →+* L) (b : PtsAt J ψ) :
    ∃ (L₀ : Type u) (_ : Field L₀) (ψ₀ : A →+* L₀) (_ : EssFT ψ₀) (ρ : L₀ →+* L)
      (h : ρ.comp ψ₀ = ψ) (b₀ : PtsAt J ψ₀), PtsAt.map J ρ h b₀ = b := by
  obtain ⟨x, hx⟩ : ∃ x, b.left (IsLocalRing.closedPoint ↑(CommRingCat.of L)) = x := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := KLOS.Neron.Spec.exists_factor_residueField L b.left x hx
  let ψ₀ : A →+* J.left.residueField x :=
    (Spec.preimage (J.left.fromSpecResidueField x ≫ J.hom)).hom
  have hψ₀ : Spec.map (CommRingCat.ofHom ψ₀) = J.left.fromSpecResidueField x ≫ J.hom := by
    have := Spec.map_preimage (J.left.fromSpecResidueField x ≫ J.hom)
    simpa [ψ₀] using this
  refine ⟨J.left.residueField x, inferInstance, ψ₀,
    KLOS.Neron.Spec.G.R2.BCD.essFT_of_point J.hom x ψ₀ hψ₀, φ.hom, ?_,
    Over.homMk (J.left.fromSpecResidueField x) (by simpa using hψ₀.symm), ?_⟩
  · have hbw := Over.w b
    simp only [Over.mk_hom] at hbw
    rw [hφ, Category.assoc, ← hψ₀, ← Spec.map_comp] at hbw
    have := congrArg CommRingCat.Hom.hom (Spec.map_injective hbw)
    ext a
    simpa using (DFunLike.congr_fun this a)
  · apply Over.OverMorphism.ext
    show Spec.map φ ≫ J.left.fromSpecResidueField x = b.left
    exact hφ.symm

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  {π : T ⟶ U}

/-- **(H3) from (H1), (H2) and additivity (stage argument).**  `cls_ψ` is injective at every
injective field point `ψ : A' → L`, `L` arbitrary. -/
theorem h3_of_ess [IsProper π] [IsDomain (Ab)] (c : Chart p Ab)
    (J : Over (Spec (CommRingCat.of (Ab)))) [GrpObj J] [IsAbelianScheme J]
    (M : ModelAJ c π J) (PB : (prodScheme c π J (Ab)).picardGroup)
    (H1 : ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (y : PtsAt J ψ),
      clsFor c π J PB ψ ψ (RingHom.comp_id ψ) y ∈ picDegZero (baseFibreπ c π ψ))
    (H2 : ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ)
      (y : PtsAt J ψ) (hmem : clsFor c π J PB ψ ψ (RingHom.comp_id ψ) y ∈
        picDegZero (baseFibreπ c π ψ)),
        M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y)
    (hadd : ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (b b' : PtsAt J ψ),
      clsFor c π J PB ψ ψ (RingHom.comp_id ψ) (b * b') =
        clsFor c π J PB ψ ψ (RingHom.comp_id ψ) b + clsFor c π J PB ψ ψ (RingHom.comp_id ψ) b') :
    ∀ {L : Type u} [Field L] (ψ : Ab →+* L), Function.Injective ψ →
      Function.Injective (clsFor c π J PB ψ ψ (RingHom.comp_id ψ)) := by
  intro L _ ψ _
  have key : ∀ b : PtsAt J ψ, clsFor c π J PB ψ ψ (RingHom.comp_id ψ) b = 0 → b = 1 := by
    intro b hb
    obtain ⟨L₀, _, ψ₀, hψ₀, ρ, h, b₀, hb₀⟩ := exists_factor_essFT J ψ b
    subst h
    have hc : clsFor c π J PB ψ₀ ψ₀ (RingHom.comp_id ψ₀) b₀ = 0 := by
      apply injective_pullbackPicardHom_baseFibreMap c π ρ rfl
      rw [map_zero]
      have := cls_map c π J PB ψ₀ ρ b₀ b hb₀
      exact this.symm.trans hb
    have hmem := H1 ψ₀ b₀
    have h1 : (Multiplicative.ofAdd (⟨_, hmem⟩ : picDegZero (baseFibreπ c π ψ₀)) :
        Multiplicative (picDegZero (baseFibreπ c π ψ₀))) = 1 := Subtype.ext hc
    have h2 : b₀ = 1 := by rw [← H2 ψ₀ hψ₀ b₀ hmem, h1, map_one]
    rw [← hb₀, h2, map_one]
  have h0 : clsFor c π J PB ψ ψ (RingHom.comp_id ψ) 1 = 0 := by
    have := hadd ψ 1 1
    rw [mul_one] at this
    exact left_eq_add.1 this
  intro b b' hbb
  have hinv : clsFor c π J PB ψ ψ (RingHom.comp_id ψ) (b * b'⁻¹) = 0 := by
    have := hadd ψ (b * b'⁻¹) b'
    rw [inv_mul_cancel_right, hbb] at this
    exact right_eq_add.1 this
  have := key _ hinv
  exact mul_inv_eq_one.1 this

end KLOS.Neron.Spec.G.R2.Export

end
