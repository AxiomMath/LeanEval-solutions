
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Central
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Monic
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MilnorIndep
import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.PencilData
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleAbelianBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.ShriekConstantCohomology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Translation of the Milnor fibre data

Translation `y ↦ y + (v, 0)` of `𝔸^{n+1}`, its pullback square, and the resulting
invariance `hmil_translate` of the Milnor-fibre cohomology (split from `MilnorFibre.lean`).
-/


section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- Translation `y ↦ y + (v, 0)` of the first `n` coordinates of `𝔸^{n+1}` (it commutes with the
pencil `x ↦ x_n`), acting on polynomials by `(translate v G)(y) = G(y + (v,0))`. -/
noncomputable def translate {n : ℕ} (v : Fin n → k) (G : MvPolynomial (Fin (n + 1)) k) :
    MvPolynomial (Fin (n + 1)) k :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) k)
    (fun j => X (Fin.castSucc j) + C (v j)) (X (Fin.last n))) G

/-- The automorphism `y ↦ y + (v, 0)` of `𝔸^{n+1}` (over `𝔸¹`), the scheme map `Spec` of
`G ↦ translate v G`. -/
noncomputable def translateHom {n : ℕ} (v : Fin n → k) : Kummer.affSpace n k ⟶ Kummer.affSpace n k :=
  Spec.map (CommRingCat.ofHom (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) k)
    (fun j => X (Fin.castSucc j) + C (v j)) (X (Fin.last n))) :
      MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k).toRingHom)

open Stacks.EtaleCohomology VanishingCycles in
/-- Cohomology of a pulled back complex along an isomorphism `θ : F ≅ F'` of schemes commuting with
maps `ι : F ⟶ Y`, `ι' : F' ⟶ Y'`, `ψ : Y ⟶ Y'` (`θ ≫ ι' = ι ≫ ψ`). -/
noncomputable def cohomologyGroupIsoOfIso {F F' Y Y' : Scheme.{u}} (θ : F ≅ F') (ι : F ⟶ Y)
    (ι' : F' ⟶ Y') (ψ : Y ⟶ Y') (h : θ.hom ≫ ι' = ι ≫ ψ)
    (K : smallEtaleDerivedCategory Y') (i : ℤ) :
    cohomologyGroup F ((smallEtaleDerivedPullbackAb ι).obj ((smallEtaleDerivedPullbackAb ψ).obj K))
        i ≅
      cohomologyGroup F' ((smallEtaleDerivedPullbackAb ι').obj K) i := by
  let e1 : (smallEtaleDerivedPullbackAb ι).obj ((smallEtaleDerivedPullbackAb ψ).obj K) ≅
      (smallEtaleDerivedPullbackAb θ.hom).obj ((smallEtaleDerivedPullbackAb ι').obj K) :=
    ((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso ι ψ)).app K) ≪≫
      eqToIso (congrArg (fun m => (smallEtaleDerivedPullbackAb m).obj K) h.symm) ≪≫
      ((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso θ.hom ι')).app K).symm
  have : IsIso (smallEtaleDerivedGlobalSectionsRestriction θ.hom) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction θ.hom
  exact (DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
    (((smallEtaleDerivedGlobalSections F).mapIso e1) ≪≫
      (asIso ((smallEtaleDerivedGlobalSectionsRestriction θ.hom).app
        ((smallEtaleDerivedPullbackAb ι').obj K))).symm)

/-- Translating by `v` and then by `w` is translating by `v + w`. -/
theorem translate_comp_translate {n : ℕ} (v w : Fin n → k) (G : MvPolynomial (Fin (n + 1)) k) :
    translate w (translate v G) = translate (v + w) G := by
  have : (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) k)
      (fun j => X (Fin.castSucc j) + C (w j)) (X (Fin.last n))) :
      MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k).comp
      (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) k)
      (fun j => X (Fin.castSucc j) + C (v j)) (X (Fin.last n)))) =
      aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) k)
      (fun j => X (Fin.castSucc j) + C ((v + w) j)) (X (Fin.last n))) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp
      ring
  exact congrArg (fun F : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k => F G)
    this

/-- Translation by `0` is the identity. -/
theorem translate_zero {n : ℕ} (G : MvPolynomial (Fin (n + 1)) k) :
    translate (0 : Fin n → k) G = G := by
  have : (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) k)
      (fun j => X (Fin.castSucc j) + C ((0 : Fin n → k) j)) (X (Fin.last n))) :
      MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  exact congrArg (fun F : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k => F G)
    this

/-- Evaluating `translate v G` at `x` is evaluating `G` at `x` shifted by `(v, 0)`. -/
theorem eval_translate {n : ℕ} (v : Fin n → k) (x : Fin (n + 1) → k)
    (G : MvPolynomial (Fin (n + 1)) k) : eval x (translate v G) = eval (x + badPoint v) G := by
  have : (MvPolynomial.aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] k).comp
      (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) k)
      (fun j => X (Fin.castSucc j) + C (v j)) (X (Fin.last n)))) =
      MvPolynomial.aeval (x + badPoint v) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [badPoint]
    · simp [badPoint]
  have h := congrArg (fun F : MvPolynomial (Fin (n + 1)) k →ₐ[k] k => F G) this
  simpa [translate, MvPolynomial.aeval_eq_eval] using h

/-- The translation commutes with the pencil map `x ↦ x_n`. -/
theorem translateHom_comp_pencilMap {n : ℕ} (v : Fin n → k) :
    translateHom v ≫ Kummer.pencilMap n k = Kummer.pencilMap n k := by
  unfold translateHom Kummer.pencilMap
  rw [← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial m a => simp [← Polynomial.C_mul_X_pow_eq_monomial, Fin.snoc_last]

/-- The translation of `𝔸^{n+1}` is an isomorphism. -/
instance isIso_translateHom {n : ℕ} (v : Fin n → k) : IsIso (translateHom v) := by
  refine ⟨translateHom (-v), ?_, ?_⟩
  · unfold translateHom
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    show translate v (translate (-v) p) = p
    rw [translate_comp_translate, neg_add_cancel, translate_zero]
  · unfold translateHom
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    show translate (-v) (translate v p) = p
    rw [translate_comp_translate, add_neg_cancel, translate_zero]

/-- The translation maps the closed point `x` to the closed point `x + (v, 0)`. -/
theorem translateHom_closedPt {n : ℕ} (v : Fin n → k) (x : Fin (n + 1) → k) :
    (translateHom v) (Kummer.closedPt n x) = Kummer.closedPt n (x + badPoint v) := by
  apply PrimeSpectrum.ext
  ext G
  change eval x (translate v G) = 0 ↔ eval (x + badPoint v) G = 0
  rw [eval_translate]

/-- Compatibility of `etaleLocalRingHomCongr` with the structure maps to the base. -/
theorem spec_etaleLocalRingHomCongr_comp_toBase (B : BigEtaleSite.{u}) {S : Scheme.{u}}
    (hS : B.Contains S) {s t : GeometricPoint S} (e : s = t) {T : Type u} [CommRing T]
    (φ : ↥(etaleLocalRing B S hS s) →+* T) :
    Spec.map (CommRingCat.ofHom (etaleLocalRingHomCongr B hS e φ)) ≫
        strictHenselizationToBase B S hS t =
      Spec.map (CommRingCat.ofHom φ) ≫ strictHenselizationToBase B S hS s := by
  subst e; rfl

/-- The base change map of strict henselizations lies over the base morphism `g`. -/
theorem baseChangeStrictHenselizationMap_comp_toBase (B : BigEtaleSite.{u})
    {X S S' X' : Scheme.{u}} (hS : B.Contains S) (hS' : B.Contains S') {f : X ⟶ S} {g : S' ⟶ S}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} (sq : IsPullback g' f' f g) (x' : GeometricPoint X') :
    baseChangeStrictHenselizationMap B hS hS' sq x' ≫
        strictHenselizationToBase B S hS ((x'.map g').map f) =
      strictHenselizationToBase B S' hS' (x'.map f') ≫ g := by
  unfold baseChangeStrictHenselizationMap baseChangeEtaleLocalRingHom
  rw [spec_etaleLocalRingHomCongr_comp_toBase]
  exact strictHenselizationSquareMap_comp B hS' hS g (x'.map f')

/-- The translation square for `translateHom v` is a pullback. -/
theorem translateHom_isPullback {n : ℕ} (v : Fin n → k) :
    IsPullback (translateHom v) (Kummer.pencilMap n k) (Kummer.pencilMap n k)
      (𝟙 (Kummer.affLine k)) :=
  IsPullback.of_horiz_isIso ⟨by rw [translateHom_comp_pencilMap, Category.comp_id]⟩

/-- Transport of a Milnor choice along `translateHom v`. -/
noncomputable def translateMilnorChoice {n : ℕ} (v : Fin n → k) {x : Fin (n + 1) → k}
    (m : Kummer.MilnorChoice n x) : Kummer.MilnorChoice n (x + badPoint v) where
  B := m.B
  hX := m.hX
  hS := m.hS
  T := m.T
  η := m.η
  hη := m.hη
  z := m.z.map (translateHom v)
  hz := by
    change Set.range ((translateHom v) ∘ m.z.hom) = _
    rw [Set.range_comp, m.hz, Set.image_singleton, translateHom_closedPt]
  t := ⟨m.t.residueField, m.t.hom ≫ baseChangeStrictHenselizationMap m.B m.hS m.hS
    (translateHom_isPullback v) m.z⟩
  e := m.e
  he := by
    rw [Category.assoc]
    have := baseChangeStrictHenselizationMap_comp_toBase m.B m.hS m.hS
      (translateHom_isPullback v) m.z
    rw [this, Category.comp_id]
    exact m.he

/-- **Transport of the Milnor fibre under an automorphism over `𝔸¹`**: for any complex `K` on
`𝔸^{n+1}`, the cohomology of the Milnor fibre at `x` of `(translateHom v)⁻¹ K` is the cohomology of
the Milnor fibre at `x + (v,0)` of `K` (for suitable choices: transport the geometric points
along `translateHom v`, which commutes with the pencil). -/
theorem exists_cohomology_milnor_translate [IsAlgClosed k] {n : ℕ} (v : Fin n → k)
    {x x' : Fin (n + 1) → k} (hx : x' = x + badPoint v)
    (K : smallEtaleDerivedCategory (Kummer.affSpace n k)) (i : ℤ) :
    ∃ (m : Kummer.MilnorChoice n x) (m' : Kummer.MilnorChoice n x'),
      Nonempty (Kummer.milnorCohomologyAb m ((smallEtaleDerivedPullbackAb (translateHom v)).obj K) i ≃+
        Kummer.milnorCohomologyAb m' K i) := by
  subst hx
  obtain ⟨m⟩ := Kummer.nonempty_milnorChoice (k := k) n x
  have sq := translateHom_isPullback (k := k) v
  have hpush := isPushout_etaleLocalRingHom_of_isIntegralHom m.B m.hX m.hS m.hS m.hX sq m.z
  refine ⟨m, translateMilnorChoice v m, ⟨Iso.addCommGroupIsoToAddEquiv
    (cohomologyGroupIsoOfIso (vanishingCyclesFibreBaseChangeIso m.B m.hX m.hS m.hS m.hX sq m.t
      hpush) _ _ (translateHom v) ?_ K i)⟩⟩
  have h1 := vanishingCyclesFibreBaseChangeIso_hom_toStrictHenselization m.B m.hX m.hS m.hS m.hX
    sq m.t hpush
  have h2 := strictHenselizationSquareMap_comp m.B m.hX m.hX (translateHom v) m.z
  exact (by
    rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc] :
    (vanishingCyclesFibreBaseChangeIso m.B m.hX m.hS m.hS m.hX sq m.t hpush).hom ≫
      (vanishingCyclesFibreToStrictHenselization m.B m.hX m.hS (Kummer.pencilMap n k)
        (m.z.map (translateHom v)) (m.t.map (baseChangeStrictHenselizationMap m.B m.hS m.hS sq m.z))
        ≫ strictHenselizationToBase m.B (Kummer.affSpace n k) m.hX (m.z.map (translateHom v))) =
    (vanishingCyclesFibreToStrictHenselization m.B m.hX m.hS (Kummer.pencilMap n k) m.z m.t ≫
      strictHenselizationToBase m.B (Kummer.affSpace n k) m.hX m.z) ≫ translateHom v)

/-- The `k`-algebra endomorphism `y ↦ y + (v,0)` of `k[x₀,…,x_n]` underlying `translate`. -/
noncomputable def translateAlgHom {n : ℕ} (v : Fin n → k) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) k)
    (fun j => X (Fin.castSucc j) + C (v j)) (X (Fin.last n)))

/-- Value of `translateAlgHom` on a polynomial. -/
theorem translateAlgHom_apply {n : ℕ} (v : Fin n → k) (G : MvPolynomial (Fin (n + 1)) k) :
    translateAlgHom v G = translate v G := rfl

/-- `translateHom v` is `Spec` of `translateAlgHom v`. -/
theorem translateHom_eq {n : ℕ} (v : Fin n → k) :
    translateHom v = Spec.map (CommRingCat.ofHom (translateAlgHom v).toRingHom) := rfl

/-- Translation preserves being a unit. -/
theorem isUnit_translate {n : ℕ} (v : Fin n → k) (G : MvPolynomial (Fin (n + 1)) k) :
    IsUnit (algebraMap (MvPolynomial (Fin (n + 1)) k)
      (PrincipalOpenRing k (n + 1) (translate v G)) (translateAlgHom v G)) := by
  rw [translateAlgHom_apply]
  exact Kummer.isUnit_G _

/-- The ring map `k[x][1/G] → k[x][1/translate v G]` induced by the translation. -/
noncomputable def translateLocRingHom {n : ℕ} (v : Fin n → k) (G : MvPolynomial (Fin (n + 1)) k) :
    PrincipalOpenRing k (n + 1) G →+* PrincipalOpenRing k (n + 1) (translate v G) :=
  IsLocalization.Away.lift (S := PrincipalOpenRing k (n + 1) G) G
    (g := (algebraMap _ (PrincipalOpenRing k (n + 1) (translate v G))).comp
      (translateAlgHom v).toRingHom) (isUnit_translate v G)

/-- `translateLocRingHom` composed with the localization map. -/
theorem translateLocRingHom_comp {n : ℕ} (v : Fin n → k) (G : MvPolynomial (Fin (n + 1)) k) :
    (translateLocRingHom v G).comp (algebraMap _ (PrincipalOpenRing k (n + 1) G)) =
      (algebraMap _ (PrincipalOpenRing k (n + 1) (translate v G))).comp
        (translateAlgHom v).toRingHom :=
  IsLocalization.lift_comp _

/-- `translateLocRingHom` is compatible with `algebraMap`. -/
theorem translateLocRingHom_algebraMap {n : ℕ} (v : Fin n → k) (G : MvPolynomial (Fin (n + 1)) k) :
    translateLocRingHom v G (algebraMap _ (PrincipalOpenRing k (n + 1) G) G) =
      algebraMap _ (PrincipalOpenRing k (n + 1) (translate v G)) (translate v G) :=
  congrArg (fun f => f G) (translateLocRingHom_comp v G)

/-- `U_{translate v G}` is the preimage of `U_G` under `translateHom v`. -/
theorem isPullback_translate {n : ℕ} (v : Fin n → k) (G : MvPolynomial (Fin (n + 1)) k) :
    IsPullback (Spec.map (CommRingCat.ofHom (translateLocRingHom v G)))
      (Kummer.openImm (translate v G)) (Kummer.openImm G) (translateHom v) := by
  have hM : (Submonoid.powers G).map (translateAlgHom v).toRingHom =
      Submonoid.powers (translate v G) := by
    rw [AlgHom.toRingHom_eq_coe, Submonoid.map_powers]; rfl
  haveI : IsLocalization ((Submonoid.powers G).map (translateAlgHom v).toRingHom)
      (PrincipalOpenRing k (n + 1) (translate v G)) := by
    rw [hM]; infer_instance
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization (translateAlgHom v).toRingHom
      (translateLocRingHom v G) (translateLocRingHom_comp v G) (Submonoid.powers G))).flip

open KummerBridge QuadraticCover in
/-- The inverse image of the Kummer sheaf `L_G` along `Spec φ` for a ring map
`φ : k[x][1/G] → k[y][1/G']` with `φ G = G'` is `L_{G'}` (the Kummer cover is stable under base
change). -/
theorem nonempty_inverseImage_kummerSheaf_iso_of_map {n m : ℕ} (G : MvPolynomial (Fin n) k)
    (G' : MvPolynomial (Fin m) k) (hk : ringChar k ≠ 2)
    (φ : PrincipalOpenRing k n G →+* PrincipalOpenRing k m G')
    (h : φ (algebraMap _ _ G) = algebraMap _ _ G') :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
      (Spec.map (CommRingCat.ofHom φ))).obj (Kummer.kummerSheaf k ℓ G hk) ≅
      Kummer.kummerSheaf k ℓ G' hk) := by
  let g0 := algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n G) G
  suffices H : ∀ g'' : PrincipalOpenRing k m G', φ g0 = g'' →
      Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
        (Spec.map (CommRingCat.ofHom φ))).obj
          (Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (coverHom g0)).unit.app
            (Kummer.constSheaf ℓ (Kummer.U k G)))) ≅
        Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (coverHom g'')).unit.app
            (Kummer.constSheaf ℓ (Kummer.U k G')))) from H _ h
  rintro g'' rfl
  obtain ⟨g', hg'⟩ := exists_isPullback_coverHom (G := g0) φ
  obtain ⟨e₁⟩ := nonempty_inverseImage_cokernel_unit_iso (ZMod ℓ) (coverHom g0)
    (Spec.map (CommRingCat.ofHom φ)) g' (coverHom (φ g0)) hg' (Kummer.constSheaf ℓ (Kummer.U k G))
  let e₂ : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (Spec.map (CommRingCat.ofHom φ))).obj
      (Kummer.constSheaf ℓ (Kummer.U k G)) ≅ Kummer.constSheaf ℓ (Kummer.U k G') :=
    (etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) (Spec.map (CommRingCat.ofHom φ))).app _
  exact ⟨e₁ ≪≫ Limits.cokernel.mapIso _ _ e₂
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (coverHom (φ g0)) ⋙
      etaleModuleDirectImage.{u, 0} (ZMod ℓ) (coverHom (φ g0))).mapIso e₂)
    ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (coverHom (φ g0))).unit.naturality
      e₂.hom).symm⟩

/-- `(translateHom v)⁻¹ (j_! L_G) ≅ j_! L_{translate v G}`: `translateHom v` identifies
`U_{translate v G}` with the preimage of `U_G` (open-immersion base change of `j_!`), and the
Kummer double covers `y² = G` and `y² = translate v G` correspond (cover pullback). -/
theorem nonempty_pullback_extByZeroKummer_translate (hk : ringChar k ≠ 2) {n : ℕ} (v : Fin n → k)
    (G : MvPolynomial (Fin (n + 1)) k) :
    Nonempty ((smallEtaleDerivedPullbackAb (translateHom v)).obj (Kummer.extByZeroKummer ℓ hk G) ≅
      Kummer.extByZeroKummer ℓ hk (translate v G)) := by
  classical
  obtain ⟨e⟩ := nonempty_inverseImage_kummerSheaf_iso_of_map (ℓ := ℓ) G (translate v G) hk
    (translateLocRingHom v G) (translateLocRingHom_algebraMap v G)
  let sq := isPullback_translate v G
  let M : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (translateHom v)).obj
      ((etaleModuleExtensionByZero (ZMod ℓ) (Kummer.openImm G)).obj
        (Kummer.kummerSheaf k ℓ G hk)) ≅
      (etaleModuleExtensionByZero (ZMod ℓ) (Kummer.openImm (translate v G))).obj
        (Kummer.kummerSheaf k ℓ (translate v G) hk) :=
    ((etaleModuleInverseImageExtensionByZeroIso (ZMod ℓ) sq).app _).symm ≪≫
      (etaleModuleExtensionByZero (ZMod ℓ) (Kummer.openImm (translate v G))).mapIso e
  refine ⟨?_⟩
  unfold Kummer.extByZeroKummer
  exact ((Functor.mapDerivedCategorySingleFunctor
      (smallEtalePullbackAb (translateHom v)) 0).app _) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (((etaleModuleForgetPullbackAbIso (ZMod ℓ) (translateHom v)).app _) ≪≫
        (etaleModuleForgetAb (ZMod ℓ) _).mapIso M)

/-- **Translation invariance** of Milnor fibre cohomology: the translation `y ↦ y + (v,0)` is an
automorphism of `𝔸^{n+1}` over `𝔸¹`, carrying `x` to `x + (v,0)` and `U_{translate v G}` onto
`U_G` (with `L_{translate v G}` the pullback of `L_G`). -/
theorem hmil_translate [IsAlgClosed k] [NeZero (ℓ : k)] (hk : ringChar k ≠ 2) {n : ℕ} (v : Fin n → k)
    (G : MvPolynomial (Fin (n + 1)) k) {x x' : Fin (n + 1) → k} (hx : x' = x + badPoint v)
    (m : Kummer.MilnorChoice n x) (m' : Kummer.MilnorChoice n x') (i : ℤ) :
    Nonempty (Kummer.Hmil ℓ hk (translate v G) m i ≃ₗ[ZMod ℓ] Kummer.Hmil ℓ hk G m' i) := by
  classical
  obtain ⟨m₀, m₀', ⟨e⟩⟩ := exists_cohomology_milnor_translate v hx (Kummer.extByZeroKummer ℓ hk G) i
  obtain ⟨iso⟩ := nonempty_pullback_extByZeroKummer_translate (ℓ := ℓ) hk v G
  obtain ⟨e₁⟩ := hmil_indep (ℓ := ℓ) hk (translate v G) m m₀ i
  obtain ⟨e₃⟩ := hmil_indep (ℓ := ℓ) hk G m₀' m' i
  let e₂ : Kummer.Hmil ℓ hk (translate v G) m₀ i ≃+ Kummer.Hmil ℓ hk G m₀' i :=
    (Iso.addCommGroupIsoToAddEquiv
      (Kummer.milnorCohomologyAbIso m₀ iso.symm i)).trans e
  exact ⟨(e₁.trans (LinearEquiv.ofBijective (e₂.toAddMonoidHom.toZModLinearMap ℓ)
    e₂.bijective)).trans e₃⟩

end LocalModel
end ChowlaDraft
