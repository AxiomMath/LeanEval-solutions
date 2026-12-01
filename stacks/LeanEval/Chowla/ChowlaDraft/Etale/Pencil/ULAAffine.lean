module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULAModel

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Universal local acyclicity of the pencil: affine charts (algebraic data and geometry)
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil

section Pencil

variable (k : Type u) [Field k] [DecidableEq k] (f g : k[X]) (t : ℕ)

section AffineGeo

variable {k : Type u} [Field k] [DecidableEq k] {f g : k[X]} {t : ℕ}
  {V : (pencilBase k).Opens} {P : PrimeSpectrum (FibreRing k t)}

namespace AffineChartAlgData

variable (D : AffineChartAlgData (f := f) (g := g) V P)

/-- `R = B_b`. -/
abbrev R : Type u := Localization.Away D.b

/-- The localised element `u₀ ∏_{i∉K} τ(z_i)`. -/
def a : MvPolynomial (Fin t) D.R := D.u₀ * D.τ (∏ i ∈ D.Kᶜ, MvPolynomial.X i)

/-- The affine source `A = R[h]_a`. -/
abbrev A : Type u := Localization.Away D.a

/-- `B[h] → A`. -/
def lam : FibreRing k t →+* D.A :=
  (algebraMap (MvPolynomial (Fin t) D.R) D.A).comp
    (MvPolynomial.map (algebraMap (BaseRing k) D.R))

/-- `R[z] → A`. -/
def sig : MvPolynomial (Fin t) D.R →+* D.A :=
  (algebraMap (MvPolynomial (Fin t) D.R) D.A).comp D.τ.toRingEquiv.toRingHom

instance isOpenImmersion_specLam : IsOpenImmersion (Spec.map (CommRingCat.ofHom D.lam)) := by
  have h1 := isOpenImmersion_specMap_mvPolynomial_map (σ := Fin t) D.b
  have h2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin t) D.R) D.A))) := IsOpenImmersion.of_isLocalization D.a
  have : Spec.map (CommRingCat.ofHom D.lam) = Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin t) D.R) D.A)) ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.map (σ := Fin t) (algebraMap (BaseRing k) D.R))) := by
    rw [← Spec.map_comp]; rfl
  rw [this]; infer_instance

instance isOpenImmersion_specSig : IsOpenImmersion (Spec.map (CommRingCat.ofHom D.sig)) := by
  have h2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin t) D.R) D.A))) := IsOpenImmersion.of_isLocalization D.a
  haveI : IsIso (CommRingCat.ofHom D.τ.toRingEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 D.τ.toRingEquiv.bijective
  have : Spec.map (CommRingCat.ofHom D.sig) = Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin t) D.R) D.A)) ≫ Spec.map (CommRingCat.ofHom
      D.τ.toRingEquiv.toRingHom) := by
    rw [← Spec.map_comp]; rfl
  rw [this]; infer_instance

lemma isUnit_a : IsUnit (algebraMap (MvPolynomial (Fin t) D.R) D.A D.a) :=
  IsLocalization.Away.algebraMap_isUnit _

lemma isUnit_u₀ : IsUnit (algebraMap (MvPolynomial (Fin t) D.R) D.A D.u₀) :=
  isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact D.isUnit_a)

lemma isUnit_tauRest : IsUnit (algebraMap (MvPolynomial (Fin t) D.R) D.A
    (D.τ (∏ i ∈ D.Kᶜ, MvPolynomial.X i))) :=
  isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact D.isUnit_a)

lemma exists_prime_lam : ∃ q : PrimeSpectrum D.A, PrimeSpectrum.comap D.lam q = P := by
  have hQ : D.Q ∈ Set.range (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin t) D.R) D.A)) := by
    rw [PrimeSpectrum.localization_away_comap_range D.A D.a]; exact D.hQa
  obtain ⟨q, hq⟩ := hQ
  refine ⟨q, PrimeSpectrum.ext ?_⟩
  have : PrimeSpectrum.comap D.lam q = PrimeSpectrum.comap
      (MvPolynomial.map (algebraMap (BaseRing k) D.R)) (PrimeSpectrum.comap
      (algebraMap (MvPolynomial (Fin t) D.R) D.A) q) := rfl
  rw [this, hq]
  exact D.hQ

lemma mem_V_of_prime (q : PrimeSpectrum D.A) :
    PrimeSpectrum.comap (algebraMap (BaseRing k) D.A) q ∈ V := by
  apply D.hbV
  intro hb
  have hu : IsUnit (algebraMap (BaseRing k) D.A D.b) := by
    have h1 : IsUnit (algebraMap (BaseRing k) D.R D.b) := IsLocalization.Away.algebraMap_isUnit _
    have h2 : algebraMap (BaseRing k) D.A D.b = algebraMap (MvPolynomial (Fin t) D.R) D.A
        (MvPolynomial.C (algebraMap (BaseRing k) D.R D.b)) := rfl
    rw [h2]
    exact (h1.map MvPolynomial.C).map _
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb hu)

lemma lam_norm : D.lam (pencilNorm k f g t) =
    algebraMap (MvPolynomial (Fin t) D.R) D.A D.u₀ * D.sig (∏ i ∈ D.K, MvPolynomial.X i ^ D.m i) := by
  have := congrArg (algebraMap (MvPolynomial (Fin t) D.R) D.A) D.hN
  rw [map_mul] at this
  exact this

lemma sig_coordProd : D.sig (coordProd D.R t) =
    D.sig (∏ i ∈ D.K, MvPolynomial.X i) * algebraMap (MvPolynomial (Fin t) D.R) D.A
      (D.τ (∏ i ∈ D.Kᶜ, MvPolynomial.X i)) := by
  rw [coordProd, ← Finset.prod_mul_prod_compl D.K, map_mul]
  rfl

lemma lam_norm_mem_iff (q : PrimeSpectrum D.A) :
    D.lam (pencilNorm k f g t) ∈ q.asIdeal ↔ D.sig (coordProd D.R t) ∈ q.asIdeal := by
  rw [D.lam_norm, D.sig_coordProd]
  rw [Ideal.unit_mul_mem_iff_mem _ D.isUnit_u₀, mul_comm,
    Ideal.unit_mul_mem_iff_mem _ D.isUnit_tauRest]
  haveI := q.isPrime
  rw [map_prod, map_prod, Ideal.IsPrime.prod_mem_iff, Ideal.IsPrime.prod_mem_iff]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [map_pow]
  exact q.isPrime.pow_mem_iff_mem _ (D.hm i hi)

/-- The map `B → A`. -/
def bA : BaseRing k →+* D.A := D.lam.comp (algebraMap (BaseRing k) (FibreRing k t))

end AffineChartAlgData

variable {C : PencilCompactification k f g t}
  (D : AffineChartAlgData (f := f) (g := g) V P)

/-- The open immersion `Spec A → Xbar`. -/
def AffineChartAlgData.phi' (C : PencilCompactification k f g t) : Spec (CommRingCat.of D.A) ⟶ C.Xbar :=
  Spec.map (CommRingCat.ofHom D.lam) ≫ chartAffine k t ≫ C.e.inv

instance (C : PencilCompactification k f g t) : IsOpenImmersion (D.phi' C) := by
  unfold AffineChartAlgData.phi'; infer_instance

lemma AffineChartAlgData.phi'_comp_π : D.phi' C ≫ C.π = Spec.map (CommRingCat.ofHom D.bA) := by
  unfold AffineChartAlgData.phi'
  have h1 : C.e.inv ≫ C.π = projectiveSpaceπ k t := by
    rw [← C.e_comm]; simp [projectiveSpaceπ]
  rw [Category.assoc, Category.assoc, h1]
  have : chartAffine k t ≫ projectiveSpaceπ k t =
      Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (FibreRing k t))) :=
    chartAffine_comp_π k t
  rw [this, ← Spec.map_comp]
  rfl

lemma AffineChartAlgData.phi'_mem_range (y : PrimeSpectrum D.A) :
    (D.phi' C).base y ∈ Set.range C.j.base ↔ D.lam (pencilNorm k f g t) ∉ y.asIdeal := by
  have hinj : Function.Injective C.e.hom.base := by
    exact (Scheme.Hom.isOpenEmbedding C.e.hom).injective
  have h1 : (D.phi' C).base y ∈ Set.range C.j.base ↔
      C.e.hom.base ((D.phi' C).base y) ∈ Set.range (C.j ≫ C.e.hom).base := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, by simp [← hw]⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, hinj (by simpa using hw)⟩
  rw [h1, C.j_chart]
  have h2 : C.e.hom.base ((D.phi' C).base y) =
      (chartAffine k t).base ((Spec.map (CommRingCat.ofHom D.lam)).base y) := by
    unfold AffineChartAlgData.phi'
    have h3 : ∀ z, C.e.hom.base (C.e.inv.base z) = z := fun z => by
      have := Scheme.Hom.comp_apply C.e.inv C.e.hom z
      rw [Iso.inv_hom_id] at this
      simpa using this.symm
    show C.e.hom.base (C.e.inv.base ((chartAffine k t).base ((Spec.map (CommRingCat.ofHom D.lam)).base y))) = _
    rw [h3]
  rw [h2]
  have hinj2 : Function.Injective (chartAffine k t).base :=
    (Scheme.Hom.isOpenEmbedding (chartAffine k t)).injective
  have hr : Set.range (chartJ k f g t).base = (chartAffine k t).base ''
      Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap (FibreRing k t) (AffineRing k f g t)))).base := by
    unfold chartJ; rw [← Set.range_comp]; rfl
  rw [hr, hinj2.mem_set_image]
  have := PrimeSpectrum.localization_away_comap_range (AffineRing k f g t) (pencilNorm k f g t)
  have hmem : (Spec.map (CommRingCat.ofHom D.lam)).base y ∈ Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap (FibreRing k t) (AffineRing k f g t)))).base ↔
      (PrimeSpectrum.comap D.lam y) ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (FibreRing k t) (AffineRing k f g t))) := Iff.rfl
  rw [hmem, this]
  exact Iff.rfl

lemma AffineChartAlgData.range_snd_iff (φ0 : Spec (CommRingCat.of D.A) ⟶ C.Xbar)
    (h : φ0 = D.phi' C) (y : PrimeSpectrum D.A) :
    y ∈ Set.range (pullback.snd C.j φ0).base ↔ D.lam (pencilNorm k f g t) ∉ y.asIdeal := by
  rw [← D.phi'_mem_range (C := C) y, ← h]
  have := IsOpenImmersion.range_pullbackSnd C.j φ0
  rw [this]
  rfl

lemma AffineChartAlgData.mem_V (y : PrimeSpectrum D.A) :
    (Spec.map (CommRingCat.ofHom D.bA)).base y ∈ V := by
  apply D.hbV
  intro hb
  have hu : IsUnit (D.bA D.b) := by
    have h1 : IsUnit (algebraMap (BaseRing k) D.R D.b) := IsLocalization.Away.algebraMap_isUnit _
    have h2 : D.bA D.b = algebraMap (MvPolynomial (Fin t) D.R) D.A
        (MvPolynomial.C (algebraMap (BaseRing k) D.R D.b)) := by
      simp [AffineChartAlgData.bA, AffineChartAlgData.lam]
    rw [h2]
    exact (h1.map MvPolynomial.C).map _
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb hu)

lemma AffineChartAlgData.range_torus_iff (y : PrimeSpectrum D.A) :
    (Spec.map (CommRingCat.ofHom D.sig)).base y ∈ Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t)))).base ↔
      D.lam (pencilNorm k f g t) ∉ y.asIdeal := by
  rw [D.lam_norm_mem_iff y]
  have := PrimeSpectrum.localization_away_comap_range (coordTorus D.R t) (coordProd D.R t)
  have hmem : (Spec.map (CommRingCat.ofHom D.sig)).base y ∈ Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t)))).base ↔
      (PrimeSpectrum.comap D.sig y) ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t))) := Iff.rfl
  rw [hmem, this]
  exact Iff.rfl

lemma AffineChartAlgData.mem_V_R (y : PrimeSpectrum D.R) :
    (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) D.R))).base y ∈ V := by
  apply D.hbV
  intro hb
  have h1 : IsUnit (algebraMap (BaseRing k) D.R D.b) := IsLocalization.Away.algebraMap_isUnit _
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb h1)

lemma appTop_specMap_ΓSpecIso_inv {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S') (a : S) :
    Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom φ)) ((Scheme.ΓSpecIso (CommRingCat.of S)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of S')).inv (φ a) :=
  (congrArg (fun F => F a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm

lemma prod_X_pow_eq {n : ℕ} (K : Finset (Fin n)) (m : Fin n → ℕ) {R : Type*} [CommRing R] :
    (∏ i ∈ K, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ m i) =
      (∏ i ∈ K, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (m i / 2)) ^ 2 *
        ∏ i ∈ K.filter (fun i => Odd (m i)), (MvPolynomial.X i : MvPolynomial (Fin n) R) := by
  classical
  rw [← Finset.prod_pow, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul]
  by_cases h : Odd (m i)
  · simp only [h, if_true]
    rw [← pow_succ]; congr 1; obtain ⟨c, hc⟩ := h; omega
  · simp only [h, if_false, mul_one]
    congr 1; rw [Nat.not_odd_iff_even] at h; obtain ⟨c, hc⟩ := h; omega

/-- Algebraic chart data around a point of the compactification produces a `PencilChartPre`, assuming `2 ≠ 0` in `k`. -/
theorem AffineChartAlgData.nonempty_pencilChartPre (D : AffineChartAlgData (f := f) (g := g) V P)
    (C : PencilCompactification k f g t) (x : ↥(C.π ⁻¹ᵁ V)) (h2 : (2 : k) ≠ 0)
    (hx : (chartAffine k t).base P = C.e.hom.base x.1) : Nonempty (PencilChartPre C V x) := by
  classical
  set ι := (C.π ⁻¹ᵁ V).ι with hι
  -- the open immersion `φW`
  have hrφ : Set.range (D.phi' C).base ⊆ Set.range ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show C.π.base ((D.phi' C).base y) ∈ V
    have := Scheme.Hom.comp_apply (D.phi' C) C.π y
    rw [← this, D.phi'_comp_π]
    exact D.mem_V y
  obtain ⟨φW, hφ⟩ : ∃ φW : Spec (CommRingCat.of D.A) ⟶ (C.π ⁻¹ᵁ V).toScheme, φW ≫ ι = D.phi' C :=
    ⟨IsOpenImmersion.lift ι (D.phi' C) hrφ, IsOpenImmersion.lift_fac _ _ _⟩
  haveI : IsOpenImmersion φW := by
    haveI : IsOpenImmersion (φW ≫ ι) := by rw [hφ]; infer_instance
    exact IsOpenImmersion.of_comp φW ι
  -- the open immersion `ρ`
  have hrρ : Set.range (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) D.R))).base ⊆
      Set.range V.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact D.mem_V_R y
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Spec (CommRingCat.of D.R) ⟶ V.toScheme,
      ρ ≫ V.ι = Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) D.R)) :=
    ⟨IsOpenImmersion.lift V.ι _ hrρ, IsOpenImmersion.lift_fac _ _ _⟩
  haveI : IsOpenImmersion ρ := by
    haveI : IsOpenImmersion (ρ ≫ V.ι) := by
      rw [hρ]; exact IsOpenImmersion.of_isLocalization D.b
    exact IsOpenImmersion.of_comp ρ V.ι
  -- the pullback
  set T := pullback C.j (φW ≫ ι) with hT
  set q : T ⟶ pencilAffine k f g t := pullback.fst C.j (φW ≫ ι) with hq
  set p : T ⟶ Spec (CommRingCat.of D.A) := pullback.snd C.j (φW ≫ ι) with hp
  haveI : IsOpenImmersion p := inferInstance
  have hrange : ∀ y : PrimeSpectrum D.A, y ∈ Set.range p.base ↔
      D.lam (pencilNorm k f g t) ∉ y.asIdeal := fun y =>
    D.range_snd_iff (C := C) (φW ≫ ι) hφ y
  -- the torus map
  have hrE : Set.range (p ≫ Spec.map (CommRingCat.ofHom D.sig)).base ⊆
      Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t)))).base := by
    rintro _ ⟨z, rfl⟩
    have hz := (hrange (p.base z)).1 ⟨z, rfl⟩
    exact (D.range_torus_iff (p.base z)).2 hz
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t)))) :=
    IsOpenImmersion.of_isLocalization (coordProd D.R t)
  obtain ⟨e, he⟩ : ∃ e : T ⟶ Spec (CommRingCat.of (coordTorus D.R t)),
      e ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t))) =
        p ≫ Spec.map (CommRingCat.ofHom D.sig) :=
    ⟨IsOpenImmersion.lift _ _ hrE, IsOpenImmersion.lift_fac _ _ _⟩
  have hPB : IsPullback e p (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t))))
      (Spec.map (CommRingCat.ofHom D.sig)) := by
    refine IsOpenImmersion.isPullback e p _ _ he.symm ?_
    refine TopologicalSpace.Opens.ext (Set.ext fun y => ?_)
    change (Spec.map (CommRingCat.ofHom D.sig)).base y ∈ Set.range _ ↔ y ∈ Set.range p.base
    rw [D.range_torus_iff y]
    exact (hrange y).symm
  -- the norm identity
  have hsq : (q ≫ Spec.map (CommRingCat.ofHom (algebraMap (FibreRing k t) (AffineRing k f g t)))) =
      p ≫ Spec.map (CommRingCat.ofHom D.lam) := by
    rw [← cancel_mono (chartAffine k t)]
    have h1 : q ≫ chartJ k f g t = p ≫ Spec.map (CommRingCat.ofHom D.lam) ≫ chartAffine k t := by
      calc q ≫ chartJ k f g t = q ≫ C.j ≫ C.e.hom := by rw [C.j_chart]
        _ = p ≫ (φW ≫ ι) ≫ C.e.hom := by
          rw [← Category.assoc, pullback.condition, Category.assoc]
        _ = p ≫ D.phi' C ≫ C.e.hom := by rw [hφ]
        _ = p ≫ Spec.map (CommRingCat.ofHom D.lam) ≫ chartAffine k t := by
          unfold AffineChartAlgData.phi'; simp
    simpa [chartJ] using h1
  have hqN : Scheme.Hom.appTop q ((Scheme.ΓSpecIso (CommRingCat.of (AffineRing k f g t))).inv
        (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t))) =
      Scheme.Hom.appTop p ((Scheme.ΓSpecIso (CommRingCat.of D.A)).inv (D.lam (pencilNorm k f g t))) := by
    have := congrArg (fun F => Scheme.Hom.appTop F
      ((Scheme.ΓSpecIso (CommRingCat.of (FibreRing k t))).inv (pencilNorm k f g t))) hsq
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
    rw [appTop_specMap_ΓSpecIso_inv, appTop_specMap_ΓSpecIso_inv] at this
    exact this
  have hpe : ∀ r : MvPolynomial (Fin t) D.R, Scheme.Hom.appTop e
      ((Scheme.ΓSpecIso (CommRingCat.of (coordTorus D.R t))).inv
        (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t) r)) =
      Scheme.Hom.appTop p ((Scheme.ΓSpecIso (CommRingCat.of D.A)).inv (D.sig r)) := by
    intro r
    have := congrArg (fun F => Scheme.Hom.appTop F
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin t) D.R))).inv r)) he
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
    rw [appTop_specMap_ΓSpecIso_inv, appTop_specMap_ΓSpecIso_inv] at this
    exact this
  set sAlg : MvPolynomial (Fin t) D.R := ∏ i ∈ D.K, MvPolynomial.X i ^ (D.m i / 2) with hsAlg
  have hlam : D.lam (pencilNorm k f g t) = algebraMap (MvPolynomial (Fin t) D.R) D.A D.u₀ *
      D.sig sAlg ^ 2 * D.sig (coordProdOn D.R t (D.K.filter (fun i => Odd (D.m i)))) := by
    rw [D.lam_norm, prod_X_pow_eq D.K D.m, map_mul, map_pow]
    ring
  have hsun : IsUnit (Scheme.Hom.appTop p
      ((Scheme.ΓSpecIso (CommRingCat.of D.A)).inv (D.sig sAlg))) := by
    have h1 : IsUnit (Scheme.Hom.appTop q ((Scheme.ΓSpecIso (CommRingCat.of (AffineRing k f g t))).inv
        (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t)))) :=
      ((isUnit_pencilNorm k f g t).map _).map _
    rw [hqN, hlam] at h1
    simp only [map_mul, map_pow] at h1
    have key : ∀ {M : Type u} [CommRing M] (a X c : M), IsUnit (a * X ^ 2 * c) → IsUnit X :=
      fun a X c h => isUnit_of_mul_isUnit_left (y := a * X * c) (by convert h using 1; ring)
    exact key _ _ _ h1
  have hnat_alg : ∀ a : MvPolynomial (Fin t) D.R, Scheme.Hom.appTop p
      ((Scheme.ΓSpecIso (CommRingCat.of D.A)).inv (algebraMap (MvPolynomial (Fin t) D.R) D.A a)) =
      Scheme.Hom.appTop p ((Scheme.ΓSpecIso (CommRingCat.of D.A)).inv (algebraMap _ D.A a)) := fun _ => rfl
  have hbA : D.bA = (D.sig.comp (algebraMap D.R (MvPolynomial (Fin t) D.R))).comp
      (algebraMap (BaseRing k) D.R) := by
    refine RingHom.ext fun c => ?_
    simp only [AffineChartAlgData.bA, AffineChartAlgData.lam, AffineChartAlgData.sig, MvPolynomial.algebraMap_eq, RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C, RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe]
    have := D.τ.commutes (algebraMap (BaseRing k) D.R c)
    rw [MvPolynomial.algebraMap_eq] at this
    rw [this]
  refine ⟨⟨D.R, t, D.A, ?_, φW, Spec.map (CommRingCat.ofHom D.sig), ρ, ?_, ?_, T, q, p, e, IsPullback.of_hasPullback _ _, hPB,
    D.K.filter (fun i => Odd (D.m i)), D.isUnit_u₀.unit, hsun.unit, ?_⟩⟩
  · have := (isUnit_iff_ne_zero.2 h2).map (D.bA.comp (algebraMap k (BaseRing k)))
    rwa [map_ofNat] at this
  · -- mem_range
    obtain ⟨q0, hq0⟩ := D.exists_prime_lam
    refine ⟨q0, ?_⟩
    have hinj : Function.Injective ι.base := (Scheme.Hom.isOpenEmbedding ι).injective
    apply hinj
    have e1 : ι.base (φW.base q0) = (D.phi' C).base q0 := by
      rw [← hφ]; rfl
    rw [e1]
    have h3 : ∀ z, C.e.inv.base (C.e.hom.base z) = z := fun z => by
      have := Scheme.Hom.comp_apply C.e.hom C.e.inv z
      rw [Iso.hom_inv_id] at this
      simpa using this.symm
    have e2 : (Spec.map (CommRingCat.ofHom D.lam)).base q0 = P := hq0
    show C.e.inv.base ((chartAffine k t).base ((Spec.map (CommRingCat.ofHom D.lam)).base q0)) = _
    rw [e2, hx, h3]; rfl
  · -- comm
    rw [← cancel_mono V.ι]
    have lhs : φW ≫ C.π ∣_ V ≫ V.ι = Spec.map (CommRingCat.ofHom D.bA) := by
      rw [morphismRestrict_ι, ← Category.assoc, hφ, D.phi'_comp_π]
    rw [Category.assoc, lhs, Category.assoc, Category.assoc, hρ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    rw [hbA]; rfl
  · rw [hqN, hlam, hpe]
    simp only [map_mul, map_pow]
    rfl

end AffineGeo

end Pencil

end ChowlaDraft.Pencil
