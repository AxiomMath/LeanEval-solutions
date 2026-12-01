module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardFiniteHilb
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.FiniteStageContinuity
public import StacksFrontier.AlgebraicGeometry.Curves.BaseChangeTwistInputs
public import StacksFrontier.AlgebraicGeometry.Curves.ModelBaseChange

set_option maxSynthPendingDepth 3

/-!
# Finite level: the finite twist family descends to a finite subextension
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

open scoped TensorProduct

namespace KLOS.MordellWeil.Jacobian.PicFin

section Gen

variable (k : Type u) [Field k] [IsSepClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [IsCurve k f] [Smooth f]

/-- `exists_finite_twist_family` for an arbitrary cartesian square instead of the canonical one. -/
theorem exists_finite_twist_family_gen :
    ∃ (S : Finset (Stacks.Picard.ofScheme X)) (z : Stacks.Picard.ofScheme X),
      ∀ (K : Type u) [Field K] [Algebra k K] {Z : Scheme.{u}} (fZ : Z ⟶ Spec (.of K))
        (p : Z ⟶ X) (_ : IsPullback p fZ f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
        (c : Stacks.Picard.ofScheme Z),
        ∃ (m : ℤ), ∃ y ∈ S, IsNorm fZ (c + Stacks.Picard.schemePullbackClass p (y + m • z)) := by
  obtain ⟨S, z, h⟩ := exists_finite_twist_family k f
  refine ⟨S, z, ?_⟩
  intro K _ _ Z fZ p hp c
  let e := hp.isoPullback
  have hfst : e.hom ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) = p :=
    hp.isoPullback_hom_fst
  have hsnd : e.hom ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))) = fZ :=
    hp.isoPullback_hom_snd
  obtain ⟨m, y, hyS, hy⟩ := h K (Stacks.Picard.schemePullbackClass e.inv c)
  refine ⟨m, y, hyS, ?_⟩
  have hiso : IsPullback e.hom fZ (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (𝟙 _) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp [hsnd]
  have hprop : IsProper (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    inferInstance
  rw [← isNorm_pullback _ fZ e.hom (𝟙 _) hiso] at hy
  have : Stacks.Picard.schemePullbackClass e.hom (Stacks.Picard.schemePullbackClass e.inv c +
      Stacks.Picard.schemePullbackClass
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (y + m • z)) =
      c + Stacks.Picard.schemePullbackClass p (y + m • z) := by
    rw [Stacks.Picard.schemePullbackClass_add, Stacks.Picard.schemePullbackClass_comp,
      Stacks.Picard.schemePullbackClass_comp, hfst]
    simp
  rwa [this] at hy

end Gen

/-- A field extension `K/F` of extensions of `k`: forming `k`-field compositum. -/
theorem exists_compositum (E K L' : Type u) [Field E] [Field K] [Field L'] [Algebra E K]
    [Algebra E L'] :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Algebra L' K') (_ : Algebra E K')
      (_ : IsScalarTower E K K') (_ : IsScalarTower E L' K'), True := by
  have : Nontrivial (K ⊗[E] L') := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[E] L')
  letI : Field ((K ⊗[E] L') ⧸ m) := Ideal.Quotient.field m
  let φK : K →+* (K ⊗[E] L') ⧸ m :=
    (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeLeftRingHom)
  let φL : L' →+* (K ⊗[E] L') ⧸ m :=
    (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight : L' →ₐ[E] K ⊗[E] L').toRingHom
  letI : Algebra K ((K ⊗[E] L') ⧸ m) := φK.toAlgebra
  letI : Algebra L' ((K ⊗[E] L') ⧸ m) := φL.toAlgebra
  letI : Algebra E ((K ⊗[E] L') ⧸ m) := (φK.comp (algebraMap E K)).toAlgebra
  refine ⟨(K ⊗[E] L') ⧸ m, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_,
    trivial⟩
  · exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  · refine IsScalarTower.of_algebraMap_eq (fun e => ?_)
    show φK (algebraMap E K e) = φL (algebraMap E L' e)
    simp only [φK, φL, RingHom.comp_apply]
    congr 1
    simp [Algebra.TensorProduct.includeLeftRingHom]

section Spread

variable (L : Type u) [Field L] {X : Scheme.{u}} (f : X ⟶ Spec (.of L))

local notation3 "𝔞[" F "]" => Spec.map (CommRingCat.ofHom (algebraMap L F))

theorem specMap_algebraMap_eq {F F' : Type u} [Field F] [Field F'] [Algebra L F] [Algebra L F']
    (φ : F →+* F') (h : φ.comp (algebraMap L F) = algebraMap L F') :
    𝔞[F'] = Spec.map (CommRingCat.ofHom φ) ≫ 𝔞[F] := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact (congrArg (fun g : L →+* F' => g x) h).symm

/-- The map of base changes `X_{F'} ⟶ X_F` induced by a ring map `F ⟶ F'` of `L`-algebras. -/
def qMap {F F' : Type u} [Field F] [Field F'] [Algebra L F] [Algebra L F'] (φ : F →+* F')
    (h : φ.comp (algebraMap L F) = algebraMap L F') :
    pullback f 𝔞[F'] ⟶ pullback f 𝔞[F] :=
  pullback.map f 𝔞[F'] f 𝔞[F] (𝟙 X) (Spec.map (CommRingCat.ofHom φ)) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id]; exact specMap_algebraMap_eq L φ h)

theorem qMap_fst {F F' : Type u} [Field F] [Field F'] [Algebra L F] [Algebra L F'] (φ : F →+* F')
    (h : φ.comp (algebraMap L F) = algebraMap L F') :
    qMap L f φ h ≫ pullback.fst f 𝔞[F] = pullback.fst f 𝔞[F'] := by
  rw [qMap, pullback.lift_fst, Category.comp_id]

theorem qMap_snd {F F' : Type u} [Field F] [Field F'] [Algebra L F] [Algebra L F'] (φ : F →+* F')
    (h : φ.comp (algebraMap L F) = algebraMap L F') :
    qMap L f φ h ≫ pullback.snd f 𝔞[F] =
      pullback.snd f 𝔞[F'] ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [qMap, pullback.lift_snd]

theorem qMap_comp {F F' F'' : Type u} [Field F] [Field F'] [Field F''] [Algebra L F]
    [Algebra L F'] [Algebra L F''] (φ : F →+* F') (h : φ.comp (algebraMap L F) = algebraMap L F')
    (φ' : F' →+* F'') (h' : φ'.comp (algebraMap L F') = algebraMap L F'')
    (h'' : (φ'.comp φ).comp (algebraMap L F) = algebraMap L F'') :
    qMap L f φ' h' ≫ qMap L f φ h = qMap L f (φ'.comp φ) h'' := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, qMap_fst, qMap_fst, qMap_fst]
  · rw [Category.assoc, qMap_snd, qMap_snd, ← Category.assoc, qMap_snd, Category.assoc,
      ← Spec.map_comp]
    rfl

theorem isPullback_qMap {F F' : Type u} [Field F] [Field F'] [Algebra L F] [Algebra L F']
    (φ : F →+* F') (h : φ.comp (algebraMap L F) = algebraMap L F') :
    IsPullback (qMap L f φ h) (pullback.snd f 𝔞[F']) (pullback.snd f 𝔞[F])
      (Spec.map (CommRingCat.ofHom φ)) := by
  exact Stacks.Hilbert.isPullback_pullback_map_snd f 𝔞[F] 𝔞[F'] (Spec.map (CommRingCat.ofHom φ))
    (specMap_algebraMap_eq L φ h) (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id]; exact specMap_algebraMap_eq L φ h)

variable (L' : Type u) [Field L'] [Algebra L L']

theorem comp_algebraMap_intermediate (E : IntermediateField L L') :
    (algebraMap E L').comp (algebraMap L E) = algebraMap L L' := by
  ext x; rfl

/-- The map `X_{L'} ⟶ X_E` for an intermediate field `E`. -/
def qE (E : IntermediateField L L') : pullback f 𝔞[L'] ⟶ pullback f 𝔞[E] :=
  qMap L f (algebraMap E L') (comp_algebraMap_intermediate L L' E)

theorem spread_one [Algebra.IsAlgebraic L L'] [IsProper f]
    (y : Stacks.Picard.ofScheme (pullback f 𝔞[L'])) :
    ∃ (E : IntermediateField L L') (_ : FiniteDimensional L E)
      (y' : Stacks.Picard.ofScheme (pullback f 𝔞[E])),
      Stacks.Picard.schemePullbackClass (qE L f L' E) y' = y := by
  have : CompactSpace X := ⟨QuasiCompact.isCompact_preimage (f := f) _ isOpen_univ isCompact_univ⟩
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : CompactSpace (Over.mk f).left := ‹CompactSpace X›
  have : QuasiSeparatedSpace (Over.mk f).left := ‹QuasiSeparatedSpace X›
  obtain ⟨E, hE, p, y', hp1, hp2, hy⟩ :=
    Stacks.Picard.exists_finiteSubextension_schemePullbackClass_eq (k := L) (K := L')
      (Over.mk f) y
  refine ⟨E, hE, y', ?_⟩
  have : p = qE L f L' E := by
    refine pullback.hom_ext ?_ ?_
    · rw [hp1]; exact (qMap_fst L f _ _).symm
    · rw [hp2]; exact (qMap_snd L f _ _).symm
  rw [← this]
  exact hy

theorem comp_inclusion_intermediate {E₁ E : IntermediateField L L'} (h : E₁ ≤ E) :
    (IntermediateField.inclusion h).toRingHom.comp (algebraMap L E₁) = algebraMap L E := by
  ext x; rfl

theorem qE_comp_incl {E₁ E : IntermediateField L L'} (h : E₁ ≤ E) :
    qE L f L' E ≫ qMap L f (IntermediateField.inclusion h).toRingHom
      (comp_inclusion_intermediate L L' h) = qE L f L' E₁ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, qMap_fst, qE, qE, qMap_fst, qMap_fst]
  · rw [Category.assoc, qMap_snd, qE, qE, ← Category.assoc, qMap_snd, qMap_snd, Category.assoc,
      ← Spec.map_comp]
    rfl

theorem spread_mono {E₁ E : IntermediateField L L'} (h : E₁ ≤ E)
    {y : Stacks.Picard.ofScheme (pullback f 𝔞[L'])}
    (hy : ∃ y₁ : Stacks.Picard.ofScheme (pullback f 𝔞[E₁]),
      Stacks.Picard.schemePullbackClass (qE L f L' E₁) y₁ = y) :
    ∃ y' : Stacks.Picard.ofScheme (pullback f 𝔞[E]),
      Stacks.Picard.schemePullbackClass (qE L f L' E) y' = y := by
  obtain ⟨y₁, rfl⟩ := hy
  refine ⟨Stacks.Picard.schemePullbackClass (qMap L f (IntermediateField.inclusion h).toRingHom
    (comp_inclusion_intermediate L L' h)) y₁, ?_⟩
  rw [Stacks.Picard.schemePullbackClass_comp, qE_comp_incl]

theorem spread_finset [Algebra.IsAlgebraic L L'] [IsProper f]
    (T : Finset (Stacks.Picard.ofScheme (pullback f 𝔞[L']))) :
    ∃ (E : IntermediateField L L') (_ : FiniteDimensional L E),
      ∀ y ∈ T, ∃ y' : Stacks.Picard.ofScheme (pullback f 𝔞[E]),
        Stacks.Picard.schemePullbackClass (qE L f L' E) y' = y := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | insert a T haT ih =>
    obtain ⟨E₁, hE₁, h₁⟩ := ih
    obtain ⟨E₂, hE₂, y₂, hy₂⟩ := spread_one L f L' a
    refine ⟨E₁ ⊔ E₂, inferInstance, ?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact spread_mono L f L' le_sup_right ⟨y₂, hy₂⟩
    · exact spread_mono L f L' le_sup_left (h₁ y hy)

end Spread

section Step

variable (L : Type u) [Field L] {X : Scheme.{u}} (f : X ⟶ Spec (.of L)) (L' : Type u) [Field L']
  [Algebra L L'] (E : IntermediateField L L')

local notation3 "𝔞[" F "]" => Spec.map (CommRingCat.ofHom (algebraMap L F))

/-- Cached instance: `AddCommGroup` on the Picard group of a scheme (synthesis through the
`ofScheme`/`ofRingedSpace` abbreviations is slow and repeated for every scheme). -/
local instance (priority := high) picardAddCommGroup (Z : Scheme.{u}) :
    AddCommGroup (Stacks.Picard.ofScheme Z) := inferInstance

/-- **Descent of the finite twist family to `E`.**  If every class on every base change of
`X_{L'}` becomes normalized after a twist by `S ∪ ℤ z` (the hypothesis `hA`), and `S`, `z`
come from classes `S'`, `z'` on `X_E`, then the same holds over `E`. -/
theorem twist_at_E [IsProper f]
    (S : Finset (Stacks.Picard.ofScheme (pullback f 𝔞[L'])))
    (z : Stacks.Picard.ofScheme (pullback f 𝔞[L']))
    (S' : Finset (Stacks.Picard.ofScheme (pullback f 𝔞[E])))
    (z' : Stacks.Picard.ofScheme (pullback f 𝔞[E]))
    (hS : ∀ y ∈ S, ∃ y' ∈ S', Stacks.Picard.schemePullbackClass (qE L f L' E) y' = y)
    (hz : Stacks.Picard.schemePullbackClass (qE L f L' E) z' = z)
    (hA : ∀ (K' : Type u) [Field K'] [Algebra L' K'] {Z' : Scheme.{u}}
        (fZ' : Z' ⟶ Spec (.of K')) (p' : Z' ⟶ pullback f 𝔞[L'])
        (_ : IsPullback p' fZ' (pullback.snd f 𝔞[L'])
          (Spec.map (CommRingCat.ofHom (algebraMap L' K'))))
        (c : Stacks.Picard.ofScheme Z'),
        ∃ (m : ℤ), ∃ y ∈ S, IsNorm fZ' (c + Stacks.Picard.schemePullbackClass p' (y + m • z)))
    (K : Type u) [Field K] [Algebra E K] {Z : Scheme.{u}} (fZ : Z ⟶ Spec (.of K))
    (p : Z ⟶ pullback f 𝔞[E])
    (hp : IsPullback p fZ (pullback.snd f 𝔞[E])
      (Spec.map (CommRingCat.ofHom (algebraMap E K))))
    (c : Stacks.Picard.ofScheme Z) :
    ∃ (m : ℤ), ∃ y' ∈ S', IsNorm fZ (c + Stacks.Picard.schemePullbackClass p (y' + m • z')) := by
  have hZprop : IsProper fZ := by
    have : IsProper (pullback.snd f 𝔞[E]) := inferInstance
    exact MorphismProperty.of_isPullback hp this
  obtain ⟨K', _, _, _, _, _, _, -⟩ := exists_compositum E K L'
  have hbot : Spec.map (CommRingCat.ofHom (algebraMap L' K')) ≫
      Spec.map (CommRingCat.ofHom (algebraMap E L')) =
      Spec.map (CommRingCat.ofHom (algebraMap E K')) := by
    rw [← Spec.map_comp]; congr 1; ext x
    exact (IsScalarTower.algebraMap_apply E L' K' x).symm
  have hbot2 : Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫
      Spec.map (CommRingCat.ofHom (algebraMap E K)) =
      Spec.map (CommRingCat.ofHom (algebraMap E K')) := by
    rw [← Spec.map_comp]; congr 1; ext x
    exact (IsScalarTower.algebraMap_apply E K K' x).symm
  have hZ' : IsPullback (pullback.fst (pullback.snd f 𝔞[L'])
      (Spec.map (CommRingCat.ofHom (algebraMap L' K'))))
      (pullback.snd (pullback.snd f 𝔞[L']) (Spec.map (CommRingCat.ofHom (algebraMap L' K'))))
      (pullback.snd f 𝔞[L']) (Spec.map (CommRingCat.ofHom (algebraMap L' K'))) :=
    IsPullback.of_hasPullback _ _
  have hq : IsPullback (qE L f L' E) (pullback.snd f 𝔞[L']) (pullback.snd f 𝔞[E])
      (Spec.map (CommRingCat.ofHom (algebraMap E L'))) :=
    isPullback_qMap L f (algebraMap E L') (comp_algebraMap_intermediate L L' E)
  have hbig : IsPullback (pullback.fst (pullback.snd f 𝔞[L'])
      (Spec.map (CommRingCat.ofHom (algebraMap L' K'))) ≫ qE L f L' E)
      (pullback.snd (pullback.snd f 𝔞[L']) (Spec.map (CommRingCat.ofHom (algebraMap L' K'))))
      (pullback.snd f 𝔞[E]) (Spec.map (CommRingCat.ofHom (algebraMap E K'))) := by
    have := hZ'.paste_horiz hq
    rwa [hbot] at this
  let r := hp.lift (pullback.fst (pullback.snd f 𝔞[L'])
      (Spec.map (CommRingCat.ofHom (algebraMap L' K'))) ≫ qE L f L' E)
    (pullback.snd (pullback.snd f 𝔞[L']) (Spec.map (CommRingCat.ofHom (algebraMap L' K'))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K K')))
    (by rw [hbig.w, Category.assoc, hbot2])
  have hrp : r ≫ p = pullback.fst (pullback.snd f 𝔞[L'])
      (Spec.map (CommRingCat.ofHom (algebraMap L' K'))) ≫ qE L f L' E := hp.lift_fst _ _ _
  have hrf : r ≫ fZ = pullback.snd (pullback.snd f 𝔞[L'])
      (Spec.map (CommRingCat.ofHom (algebraMap L' K'))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K K')) := hp.lift_snd _ _ _
  have hr : IsPullback r (pullback.snd (pullback.snd f 𝔞[L'])
      (Spec.map (CommRingCat.ofHom (algebraMap L' K')))) fZ
      (Spec.map (CommRingCat.ofHom (algebraMap K K'))) := by
    refine IsPullback.of_right (h₁₂ := p) (v₁₃ := pullback.snd f 𝔞[E])
      (h₂₂ := Spec.map (CommRingCat.ofHom (algebraMap E K))) ?_ hrf hp
    rw [hrp, hbot2]; exact hbig
  obtain ⟨m, y, hyS, hy⟩ := hA K' _ _ hZ' (Stacks.Picard.schemePullbackClass r c)
  obtain ⟨y', hy'S, hy'⟩ := hS y hyS
  refine ⟨m, y', hy'S, ?_⟩
  have hw : Stacks.Picard.schemePullbackClass (qE L f L' E) (y' + m • z') = y + m • z := by
    have h1 : ∀ w, Stacks.Picard.schemePullbackClass (qE L f L' E) w =
        (Stacks.Picard.schemePullbackClassHom (qE L f L' E)) w := fun _ => rfl
    rw [h1, map_add, map_zsmul, ← h1, ← h1, hy', hz]
  have key : Stacks.Picard.schemePullbackClass r (c + Stacks.Picard.schemePullbackClass p
      (y' + m • z')) = Stacks.Picard.schemePullbackClass r c + Stacks.Picard.schemePullbackClass
      (pullback.fst (pullback.snd f 𝔞[L'])
        (Spec.map (CommRingCat.ofHom (algebraMap L' K')))) (y + m • z) := by
    rw [Stacks.Picard.schemePullbackClass_add, Stacks.Picard.schemePullbackClass_comp, hrp,
      ← Stacks.Picard.schemePullbackClass_comp, hw]
  exact (isNorm_pullback fZ _ r _ hr _).1 (key ▸ hy)

end Step

section Modules

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))

/-- A finite family of twists normalizing every class on every base change of `Y`. -/
def TwistFamily (S : Finset (Stacks.Picard.ofScheme Y)) (z : Stacks.Picard.ofScheme Y) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] {Z : Scheme.{u}} (fZ : Z ⟶ Spec (.of K))
    (p : Z ⟶ Y) (_ : IsPullback p fZ g (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (c : Stacks.Picard.ofScheme Z),
    ∃ (m : ℤ), ∃ y ∈ S, IsNorm fZ (c + Stacks.Picard.schemePullbackClass p (y + m • z))

/-- From a twist family to the conclusion of [Stacks, Tag 0B9Y] for modules. -/
theorem exists_baseChangeTwist_of_twistFamily {S : Finset (Stacks.Picard.ofScheme Y)}
    {z : Stacks.Picard.ofScheme Y} (h : TwistFamily g S z)
    (K : Type u) [Field K] [Algebra k K] {Z : Scheme.{u}} (fZ : Z ⟶ Spec (.of K))
    (p : Z ⟶ Y) (hp : IsPullback p fZ g (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (M : Z.Modules) [hM : Stacks.Ample.IsInvertibleModule Z M] :
    ∃ L₀ : Y.Modules, Stacks.Ample.IsInvertibleModule Y L₀ ∧
      Module.finrank K (cohomologyOverField K fZ (baseChangeTwist p M L₀) 0) = 1 ∧
      Module.finrank K (cohomologyOverField K fZ (baseChangeTwist p M L₀) 1) = 0 := by
  have hMs : Stacks.SheafOfModules.IsInvertible Z.toRingedSpace.presheaf
      (Stacks.RingedSpace.structureIsSheaf Z.toRingedSpace) M := hM
  obtain ⟨m, y, -, hy⟩ := h K fZ p hp (Stacks.SheafOfModules.picardClass _ _ M hMs)
  set w : Stacks.Picard.ofScheme Y := y + m • z with hw
  set L₀ := Stacks.Picard.picardRepresentative Y.toRingedSpace w with hL₀
  have hL₀s : Stacks.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (Stacks.RingedSpace.structureIsSheaf Y.toRingedSpace) L₀.obj := L₀.property
  have hpL₀ : Stacks.SheafOfModules.IsInvertible Z.toRingedSpace.presheaf
      (Stacks.RingedSpace.structureIsSheaf Z.toRingedSpace)
      ((Stacks.RingedSpace.pullbackFunctor p.toLRSHom.toShHom).obj L₀.obj) :=
    Stacks.RingedSpace.modulePullback_isInvertible_of _ _ L₀.property
  have hT : Stacks.SheafOfModules.IsInvertible Z.toRingedSpace.presheaf
      (Stacks.RingedSpace.structureIsSheaf Z.toRingedSpace) (baseChangeTwist p M L₀.obj) :=
    @Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _ _ _ _ _ _ hMs hpL₀
  have hcls := picardClass_baseChangeTwist p M L₀.obj hMs hL₀s hT
  rw [Stacks.Picard.classOf_picardRepresentative] at hcls
  have e0 := crank_picardClass fZ (baseChangeTwist p M L₀.obj) hT 0
  have e1 := crank_picardClass fZ (baseChangeTwist p M L₀.obj) hT 1
  rw [hcls] at e0 e1
  exact ⟨L₀.obj, L₀.property, by rw [← e0]; exact hy.2, by rw [← e1]; exact hy.1⟩

end Modules

section Point

variable (L : Type u) [Field L] {X : Scheme.{u}} (f : X ⟶ Spec (.of L)) [Smooth f] [Nonempty X]
  (L' : Type u) [Field L'] [Algebra L L'] [Algebra.IsSeparable L L'] [IsSepClosed L']

/-- A smooth nonempty scheme over `L` has a point over a finite subextension of `L'`, and hence
over every larger one. -/
theorem exists_point_range :
    ∃ (E₀ : IntermediateField L L') (_ : FiniteDimensional L E₀), ∀ E : IntermediateField L L',
      E₀ ≤ E → ∃ s : Spec (.of E) ⟶ X, s ≫ f = Spec.map (CommRingCat.ofHom (algebraMap L E)) := by
  obtain ⟨x, -, hfin, hsep⟩ := (dense_closedPoints_with_finite_separable_residueField_of_smooth
    f).nonempty
  let φ : CommRingCat.of L ⟶ X.residueField x :=
    (Scheme.ΓSpecIso (.of L)).inv ≫ f.appTop ≫ X.Γevaluation x
  letI : Algebra L (X.residueField x) := φ.hom.toAlgebra
  have hφ : Spec.map φ = X.fromSpecResidueField x ≫ f := by
    rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecResidueField_toSpecΓ, Category.assoc,
      Category.assoc, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  let ι : X.residueField x →ₐ[L] L' := IsSepClosed.lift
  refine ⟨ι.fieldRange, Module.Finite.equiv (AlgEquiv.ofInjectiveField ι).toLinearEquiv,
    fun E hE => ?_⟩
  let j : X.residueField x →ₐ[L] E :=
    (IntermediateField.inclusion hE).comp (AlgEquiv.ofInjectiveField ι).toAlgHom
  refine ⟨Spec.map (CommRingCat.ofHom j.toRingHom) ≫ X.fromSpecResidueField x, ?_⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  exact j.commutes a

end Point

section Final

variable (L : Type u) [Field L] {X : Scheme.{u}} (f : X ⟶ Spec (.of L)) [IsProper f]
  [IsCurve L f] [GeometricallyIrreducible f] [Smooth f]
  (L' : Type u) [Field L'] [Algebra L L'] [Algebra.IsSeparable L L'] [IsSepClosed L']

/-- **Finite-level twist family.** There is a finite subextension `E ⊆ L'` of `L` over which
a finite family of twists normalizes every class on every base change of `X_E`; moreover `X`
has an `E`-point. -/
theorem exists_finite_level_twistFamily :
    ∃ (E : IntermediateField L L') (_ : FiniteDimensional L E)
      (S' : Finset (Stacks.Picard.ofScheme
        (pullback f (Spec.map (CommRingCat.ofHom (algebraMap L E))))))
      (z' : Stacks.Picard.ofScheme
        (pullback f (Spec.map (CommRingCat.ofHom (algebraMap L E))))),
      TwistFamily (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap L E)))) S' z' ∧
      ∃ s : Spec (.of E) ⟶ X, s ≫ f = Spec.map (CommRingCat.ofHom (algebraMap L E)) := by
  classical
  have := isCurve_pullback_snd_of_smooth L L' f
  have : Nonempty X := inferInstance
  obtain ⟨S, z, hA⟩ := exists_finite_twist_family_gen L'
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap L L'))))
  obtain ⟨E₁, hE₁, hT⟩ := spread_finset L f L' (insert z S)
  obtain ⟨E₀, hE₀, hpt⟩ := exists_point_range L f L'
  have hT' : ∀ y ∈ insert z S, ∃ y' : Stacks.Picard.ofScheme
      (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap L ↥(E₁ ⊔ E₀))))),
      Stacks.Picard.schemePullbackClass (qE L f L' (E₁ ⊔ E₀)) y' = y :=
    fun y hy => spread_mono L f L' le_sup_left (hT y hy)
  choose! g hg using hT'
  refine ⟨E₁ ⊔ E₀, inferInstance, S.image g, g z, ?_, hpt _ le_sup_right⟩
  intro K _ _ Z fZ p hp c
  exact twist_at_E L f L' (E₁ ⊔ E₀) S z (S.image g) (g z)
    (fun y hy => ⟨g y, Finset.mem_image_of_mem g hy, hg y (Finset.mem_insert_of_mem hy)⟩)
    (hg z (Finset.mem_insert_self z S)) (fun K' _ _ _ fZ' p' hp' c => hA K' fZ' p' hp' c)
    K fZ p hp c

end Final

end KLOS.MordellWeil.Jacobian.PicFin

end
