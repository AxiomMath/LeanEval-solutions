module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULAAffine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Universal local acyclicity of the pencil: charts at infinity and existence of SNC charts
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

namespace ChowlaDraft.Pencil

section Pencil

variable (k : Type u) [Field k] [DecidableEq k] (f g : k[X]) (t : ℕ)

section InftyChartGeometry

open HomogeneousLocalization

section Transition

variable (k : Type u) [Field k] (t : ℕ) (i : Fin (t + 1)) (hi : i ≠ 0)

lemma chartAffine_opensRange :
    (chartAffine k t).opensRange = Proj.basicOpen (projGrading k t) (MvPolynomial.X 0) := by
  haveI : IsIso (CommRingCat.ofHom (chartEquiv (BaseRing k) t).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (chartEquiv (BaseRing k) t).bijective
  unfold chartAffine
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

include hi in
/-- The identity `a/x₀^m · (x₀/x_i)^m = a/x_i^m` in the overlap ring `A⁰_{x₀ x_i}`. -/
lemma awayMap_mul_pow_eq {m : ℕ} {a : MvPolynomial (Fin (t + 1)) (BaseRing k)}
    (ha : a ∈ projGrading k t (m • 1)) :
    HomogeneousLocalization.awayMap (projGrading k t) (X_mem_gr (BaseRing k) t i)
        (x := MvPolynomial.X 0 * MvPolynomial.X i) rfl
        (Away.mk (projGrading k t) (X_zero_mem_gr (BaseRing k) t) m a ha) *
      HomogeneousLocalization.awayMap (projGrading k t) (X_zero_mem_gr (BaseRing k) t)
        (x := MvPolynomial.X 0 * MvPolynomial.X i) (mul_comm _ _)
        (Away.mk (projGrading k t) (X_mem_gr (BaseRing k) t i) 1 (MvPolynomial.X 0)
          (by simpa using X_zero_mem_gr (BaseRing k) t)) ^ m =
    HomogeneousLocalization.awayMap (projGrading k t) (X_zero_mem_gr (BaseRing k) t)
        (x := MvPolynomial.X 0 * MvPolynomial.X i) (mul_comm _ _)
        (Away.mk (projGrading k t) (X_mem_gr (BaseRing k) t i) m a ha) := by
  rw [awayMap_mk, awayMap_mk, awayMap_mk]
  ext
  simp only [val_mul, val_pow, Away.val_mk, Localization.mk_mul, Localization.mk_pow]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, Submonoid.coe_mul, mul_pow]
  ring

include hi in
/-- **Transition between the charts `D₊(x₀)` and `D₊(x_i)`**: if `s₀ : S → 𝔸^t_B` (chart `0`) and
`s_i : S → Spec B[y]` (chart `i`) agree in `ℙ^t_B`, then for `a` homogeneous of degree `m`,
`s₀^*(a(1, h)) · (s_i^* y₀)^m = s_i^*(a(x_i := 1))`. -/
lemma appTop_dehom_mul_pow {S : Scheme.{u}} (s0 : S ⟶ Spec (CommRingCat.of (FibreRing k t)))
    (si : S ⟶ Spec (CommRingCat.of (ChartPoly k t i)))
    (h : s0 ≫ chartAffine k t = si ≫ chartAffineAt k t i) {m : ℕ}
    {a : MvPolynomial (Fin (t + 1)) (BaseRing k)} (ha : a ∈ projGrading k t m) :
    Scheme.Hom.appTop s0 ((Scheme.ΓSpecIso (CommRingCat.of (FibreRing k t))).inv
        (dehom (BaseRing k) t a)) *
      Scheme.Hom.appTop si ((Scheme.ΓSpecIso (CommRingCat.of (ChartPoly k t i))).inv
        (chartY0 i hi _)) ^ m =
    Scheme.Hom.appTop si ((Scheme.ΓSpecIso (CommRingCat.of (ChartPoly k t i))).inv
        (dehomAt (BaseRing k) t i a)) := by
  have hX0 := X_zero_mem_gr (BaseRing k) t
  have hXi := X_mem_gr (BaseRing k) t i
  have hx : (MvPolynomial.X 0 * MvPolynomial.X i : MvPolynomial (Fin (t + 1)) (BaseRing k)) ∈
      projGrading k t (1 + 1) := SetLike.mul_mem_graded hX0 hXi
  set ιW := Proj.awayι (projGrading k t) (MvPolynomial.X 0 * MvPolynomial.X i) hx (by omega)
    with hιW
  have hι0 : HomogeneousLocalization.awayMap (projGrading k t) hXi
        (x := MvPolynomial.X 0 * MvPolynomial.X i) rfl |> fun F =>
      Spec.map (CommRingCat.ofHom F) ≫ Proj.awayι (projGrading k t) (MvPolynomial.X 0) hX0 one_pos =
      ιW :=
    Proj.SpecMap_awayMap_awayι (projGrading k t) hX0 one_pos hXi rfl
  have hιi : Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap (projGrading k t) hX0
        (x := MvPolynomial.X 0 * MvPolynomial.X i) (mul_comm _ _))) ≫
        Proj.awayι (projGrading k t) (MvPolynomial.X i) hXi one_pos = ιW := by
    have := Proj.SpecMap_awayMap_awayι (projGrading k t) hXi one_pos hX0
      (x := MvPolynomial.X 0 * MvPolynomial.X i) (mul_comm _ _)
    rw [this]
  -- the common map lands in the overlap
  have hrange : Set.range (s0 ≫ chartAffine k t).base ⊆ Set.range ιW.base := by
    rintro _ ⟨z, rfl⟩
    have h0 : (s0 ≫ chartAffine k t).base z ∈ ((chartAffine k t).opensRange : Set _) :=
      ⟨s0.base z, rfl⟩
    have h1 : (s0 ≫ chartAffine k t).base z ∈ ((chartAffineAt k t i).opensRange : Set _) := by
      rw [h]; exact ⟨si.base z, rfl⟩
    rw [chartAffine_opensRange] at h0
    rw [chartAffineAt_opensRange] at h1
    have : (s0 ≫ chartAffine k t).base z ∈ (Proj.basicOpen (projGrading k t)
        (MvPolynomial.X 0 * MvPolynomial.X i) : Set _) := by
      rw [Proj.basicOpen_mul]; exact ⟨h0, h1⟩
    rw [← Proj.opensRange_awayι (projGrading k t) _ hx (by omega)] at this
    exact this
  set w : S ⟶ Spec (CommRingCat.of (Away (projGrading k t) (MvPolynomial.X 0 * MvPolynomial.X i))) :=
    IsOpenImmersion.lift ιW (s0 ≫ chartAffine k t) hrange with hw
  have hwι : w ≫ ιW = s0 ≫ chartAffine k t := IsOpenImmersion.lift_fac _ _ _
  set F0 := HomogeneousLocalization.awayMap (projGrading k t) hXi
        (x := MvPolynomial.X 0 * MvPolynomial.X i) rfl with hF0
  set Fi := HomogeneousLocalization.awayMap (projGrading k t) hX0
        (x := MvPolynomial.X 0 * MvPolynomial.X i) (mul_comm _ _) with hFi
  have h0 : s0 ≫ Spec.map (CommRingCat.ofHom (chartEquiv (BaseRing k) t).toRingHom) =
      w ≫ Spec.map (CommRingCat.ofHom F0) := by
    rw [← cancel_mono (Proj.awayι (projGrading k t) (MvPolynomial.X 0) hX0 one_pos),
      Category.assoc, Category.assoc, hι0, hwι]
    rfl
  have hi' : si ≫ Spec.map (CommRingCat.ofHom (chartEquivAt (BaseRing k) t i).toRingHom) =
      w ≫ Spec.map (CommRingCat.ofHom Fi) := by
    rw [← cancel_mono (Proj.awayι (projGrading k t) (MvPolynomial.X i) hXi one_pos),
      Category.assoc, Category.assoc, hιi, hwι, h]
    rfl
  have e0 : ∀ z, Scheme.Hom.appTop s0 ((Scheme.ΓSpecIso (CommRingCat.of (FibreRing k t))).inv
      (chartEquiv (BaseRing k) t z)) = Scheme.Hom.appTop w ((Scheme.ΓSpecIso _).inv (F0 z)) := by
    intro z
    have := congrArg (fun G => Scheme.Hom.appTop G
      ((Scheme.ΓSpecIso (CommRingCat.of (ChartRing (BaseRing k) t))).inv z)) h0
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
    rw [appTop_specMap_ΓSpecIso_inv, appTop_specMap_ΓSpecIso_inv] at this
    exact this
  have ei : ∀ z, Scheme.Hom.appTop si ((Scheme.ΓSpecIso (CommRingCat.of (ChartPoly k t i))).inv
      (chartEquivAt (BaseRing k) t i z)) = Scheme.Hom.appTop w ((Scheme.ΓSpecIso _).inv (Fi z)) := by
    intro z
    have := congrArg (fun G => Scheme.Hom.appTop G
      ((Scheme.ΓSpecIso (CommRingCat.of (ChartRingAt (BaseRing k) t i))).inv z)) hi'
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
    rw [appTop_specMap_ΓSpecIso_inv, appTop_specMap_ΓSpecIso_inv] at this
    exact this
  have hz0 : dehom (BaseRing k) t a = chartEquiv (BaseRing k) t
      (Away.mk (projGrading k t) hX0 m a (by simpa using ha)) :=
    (chartEquiv_mk (BaseRing k) t m a ha).symm
  have hzi : dehomAt (BaseRing k) t i a = chartEquivAt (BaseRing k) t i
      (Away.mk (projGrading k t) hXi m a (by simpa using ha)) :=
    (chartEquivAt_mk (BaseRing k) t i m a ha).symm
  have hy0 : chartY0 i hi (BaseRing k) = chartEquivAt (BaseRing k) t i
      (Away.mk (projGrading k t) hXi 1 (MvPolynomial.X 0) (by simpa using hX0)) := by
    rw [chartEquivAt_mk (BaseRing k) t i 1 _ (by simpa using hX0)]
    exact (dehomAt_X_ne (BaseRing k) t i ⟨0, hi.symm⟩).symm
  have a0 := e0 (Away.mk (projGrading k t) hX0 m a (by simpa using ha))
  rw [← hz0] at a0
  have ay := ei (Away.mk (projGrading k t) hXi 1 (MvPolynomial.X 0) (by simpa using hX0))
  rw [← hy0] at ay
  have aa := ei (Away.mk (projGrading k t) hXi m a (by simpa using ha))
  rw [← hzi] at aa
  have hW := congrArg (fun z => Scheme.Hom.appTop w ((Scheme.ΓSpecIso _).inv z))
    (awayMap_mul_pow_eq k t i hi (m := m) (a := a) (by simpa using ha))
  simp only [map_mul, map_pow] at hW
  rw [a0, ay, aa]
  exact hW

/-- Every point of `ℙ^t_B` lies in some `D₊(x_j)`. -/
lemma exists_X_notMem_asHomogeneousIdeal (x : _root_.Proj (projGrading k t)) :
    ∃ j : Fin (t + 1), (MvPolynomial.X j : MvPolynomial (Fin (t + 1)) (BaseRing k)) ∉
      x.asHomogeneousIdeal := by
  by_contra hcon
  push Not at hcon
  apply x.not_irrelevant_le
  intro a ha
  have key : a ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin (t + 1)))) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff] at ha
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra hall
    push Not at hall
    have hm0 : m = 0 := by
      ext j
      simpa using hall j (Set.mem_univ j)
    subst hm0
    have h1 := congrArg (fun p : MvPolynomial _ _ => p.coeff 0) ha
    have h2 := MvPolynomial.mem_support_iff.1 hm
    rw [GradedRing.proj_apply] at h1
    have h3 : ((DirectSum.decompose (projGrading k t) a 0 : projGrading k t 0) :
        MvPolynomial (Fin (t + 1)) (BaseRing k)) = MvPolynomial.homogeneousComponent 0 a :=
      MvPolynomial.decomposition.decompose'_apply a 0
    rw [h3, MvPolynomial.coeff_homogeneousComponent] at h1
    simp at h1
    exact h2 h1
  exact Ideal.span_le.2 (by
    rintro _ ⟨j, -, rfl⟩
    exact hcon j) key

end Transition

section InftyGeo

variable {k : Type u} [Field k] [DecidableEq k] {f g : k[X]} {t : ℕ}
  {V : (pencilBase k).Opens} {i : Fin (t + 1)} {hi : i ≠ 0} {P : PrimeSpectrum (ChartPoly k t i)}

namespace InftyChartAlgData

variable (D : InftyChartAlgData (f := f) (g := g) V i hi P)

/-- `R = B_b`. -/
abbrev R : Type u := Localization.Away D.b

/-- The localised element `u₀ ∏_{l ∉ K, l ≠ i0} τ(z_l)`. -/
def a : MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R :=
  D.u₀ * D.τ (∏ l ∈ (Finset.univ \ D.K).erase D.i0, MvPolynomial.X l)

/-- The affine source `A = R[y]_a`. -/
abbrev A : Type u := Localization.Away D.a

/-- `B[y] → A`. -/
def lam : ChartPoly k t i →+* D.A :=
  (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A).comp
    (MvPolynomial.map (algebraMap (BaseRing k) D.R))

/-- `R[z] → A`. -/
def sig : MvPolynomial (Fin t) D.R →+* D.A :=
  (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A).comp D.τ.toRingEquiv.toRingHom

instance isOpenImmersion_specLam : IsOpenImmersion (Spec.map (CommRingCat.ofHom D.lam)) := by
  have h1 := isOpenImmersion_specMap_mvPolynomial_map (σ := {j : Fin (t + 1) // j ≠ i}) D.b
  have h2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A))) :=
    IsOpenImmersion.of_isLocalization D.a
  have : Spec.map (CommRingCat.ofHom D.lam) = Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A)) ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.map (σ := {j : Fin (t + 1) // j ≠ i}) (algebraMap (BaseRing k) D.R))) := by
    rw [← Spec.map_comp]; rfl
  rw [this]; infer_instance

instance isOpenImmersion_specSig : IsOpenImmersion (Spec.map (CommRingCat.ofHom D.sig)) := by
  have h2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A))) :=
    IsOpenImmersion.of_isLocalization D.a
  haveI : IsIso (CommRingCat.ofHom D.τ.toRingEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 D.τ.toRingEquiv.bijective
  have : Spec.map (CommRingCat.ofHom D.sig) = Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A)) ≫ Spec.map (CommRingCat.ofHom
      D.τ.toRingEquiv.toRingHom) := by
    rw [← Spec.map_comp]; rfl
  rw [this]; infer_instance

lemma isUnit_a : IsUnit (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A D.a) :=
  IsLocalization.Away.algebraMap_isUnit _

lemma isUnit_u₀ : IsUnit (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A D.u₀) :=
  isUnit_of_mul_isUnit_left (y := algebraMap _ D.A
    (D.τ (∏ l ∈ (Finset.univ \ D.K).erase D.i0, MvPolynomial.X l))) (by rw [← map_mul]; exact D.isUnit_a)

/-- The unit `τ(∏_{rest} z_l)` in `A`, i.e. the part of the coordinate product not in `K ∪ {i0}`. -/
lemma isUnit_sig_rest :
    IsUnit (D.sig (∏ l ∈ (Finset.univ \ D.K).erase D.i0, MvPolynomial.X l)) :=
  isUnit_of_mul_isUnit_right (x := algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A D.u₀)
    (by
      have : IsUnit (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A
          (D.u₀ * D.τ (∏ l ∈ (Finset.univ \ D.K).erase D.i0, MvPolynomial.X l))) := D.isUnit_a
      rw [map_mul] at this
      exact this)

lemma exists_prime_lam : ∃ q : PrimeSpectrum D.A, PrimeSpectrum.comap D.lam q = P := by
  have hQ : D.Q ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A)) := by
    rw [PrimeSpectrum.localization_away_comap_range D.A D.a]; exact D.hQa
  obtain ⟨q, hq⟩ := hQ
  refine ⟨q, PrimeSpectrum.ext ?_⟩
  have : PrimeSpectrum.comap D.lam q = PrimeSpectrum.comap
      (MvPolynomial.map (algebraMap (BaseRing k) D.R)) (PrimeSpectrum.comap
      (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A) q) := rfl
  rw [this, hq]
  exact D.hQ

/-- The map `B → A`. -/
def bA : BaseRing k →+* D.A := D.lam.comp (algebraMap (BaseRing k) (ChartPoly k t i))

lemma mem_V_of_prime (q : PrimeSpectrum D.A) :
    PrimeSpectrum.comap (algebraMap (BaseRing k) D.A) q ∈ V := by
  apply D.hbV
  intro hb
  have hu : IsUnit (algebraMap (BaseRing k) D.A D.b) := by
    have h1 : IsUnit (algebraMap (BaseRing k) D.R D.b) := IsLocalization.Away.algebraMap_isUnit _
    have h2 : algebraMap (BaseRing k) D.A D.b = algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A
        (MvPolynomial.C (algebraMap (BaseRing k) D.R D.b)) := rfl
    rw [h2]
    exact (h1.map MvPolynomial.C).map _
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb hu)

lemma lam_chartY0 : D.lam (chartY0 i hi (BaseRing k)) = D.sig (MvPolynomial.X D.i0) := by
  have : MvPolynomial.map (algebraMap (BaseRing k) D.R) (chartY0 i hi (BaseRing k)) =
      D.τ (MvPolynomial.X D.i0) := by
    rw [D.hτ_i0]; simp [chartY0]
  simp only [lam, sig, RingHom.comp_apply, this]
  rfl

lemma lam_norm : D.lam (dehomAt (BaseRing k) t i (pencilNormHom k f g t)) =
    algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A D.u₀ *
      D.sig (∏ l ∈ D.K, MvPolynomial.X l ^ D.m l) := by
  have := congrArg (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A) D.hN
  rw [map_mul] at this
  exact this

lemma sig_coordProd : D.sig (coordProd D.R t) =
    (∏ l ∈ D.K, D.sig (MvPolynomial.X l)) *
      (D.sig (MvPolynomial.X D.i0) *
        D.sig (∏ l ∈ (Finset.univ \ D.K).erase D.i0, MvPolynomial.X l)) := by
  have hi0 : D.i0 ∈ (Finset.univ \ D.K) := by simp [D.hi0K]
  rw [coordProd, ← Finset.prod_mul_prod_compl D.K, Finset.compl_eq_univ_sdiff,
    ← Finset.mul_prod_erase _ _ hi0]
  simp only [map_mul, map_prod]

lemma lam_mem_iff (q : PrimeSpectrum D.A) :
    D.lam (chartY0 i hi (BaseRing k) * dehomAt (BaseRing k) t i (pencilNormHom k f g t)) ∈ q.asIdeal ↔
      D.sig (coordProd D.R t) ∈ q.asIdeal := by
  haveI := q.isPrime
  rw [map_mul, lam_chartY0, lam_norm, D.sig_coordProd]
  have e1 : D.sig (MvPolynomial.X D.i0) * (algebraMap _ D.A D.u₀ *
        D.sig (∏ l ∈ D.K, MvPolynomial.X l ^ D.m l)) =
      algebraMap _ D.A D.u₀ * (D.sig (MvPolynomial.X D.i0) *
        ∏ l ∈ D.K, D.sig (MvPolynomial.X l) ^ D.m l) := by
    simp only [map_prod, map_pow]; ring
  have e2 : (∏ l ∈ D.K, D.sig (MvPolynomial.X l)) *
      (D.sig (MvPolynomial.X D.i0) *
        D.sig (∏ l ∈ (Finset.univ \ D.K).erase D.i0, MvPolynomial.X l)) =
      D.sig (∏ l ∈ (Finset.univ \ D.K).erase D.i0, MvPolynomial.X l) *
        (D.sig (MvPolynomial.X D.i0) * ∏ l ∈ D.K, D.sig (MvPolynomial.X l)) := by ring
  rw [e1, e2, Ideal.unit_mul_mem_iff_mem _ D.isUnit_u₀,
    Ideal.unit_mul_mem_iff_mem _ D.isUnit_sig_rest]
  rw [Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance, Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance,
    Ideal.IsPrime.prod_mem_iff, Ideal.IsPrime.prod_mem_iff]
  refine or_congr_right (exists_congr fun l => and_congr_right fun hl => ?_)
  exact q.isPrime.pow_mem_iff_mem _ (D.hm l hl)

end InftyChartAlgData

variable {C : PencilCompactification k f g t} (D : InftyChartAlgData (f := f) (g := g) V i hi P)

lemma dehomAt_X_zero : dehomAt (BaseRing k) t i (MvPolynomial.X 0) = chartY0 i hi (BaseRing k) :=
  dehomAt_X_ne (BaseRing k) t i ⟨0, hi.symm⟩

lemma X_zero_mul_pencilNormHom_mem : (MvPolynomial.X 0 * pencilNormHom k f g t :
    MvPolynomial (Fin (t + 1)) (BaseRing k)) ∈ projGrading k t (1 + g.natDegree) :=
  SetLike.mul_mem_graded (X_zero_mem_gr (BaseRing k) t)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (pencilNormHom_isHomogeneous k f g t))

/-- The open immersion `Spec A → Xbar`. -/
def InftyChartAlgData.phi' (C : PencilCompactification k f g t) :
    Spec (CommRingCat.of D.A) ⟶ C.Xbar :=
  Spec.map (CommRingCat.ofHom D.lam) ≫ chartAffineAt k t i ≫ C.e.inv

instance (C : PencilCompactification k f g t) : IsOpenImmersion (D.phi' C) := by
  unfold InftyChartAlgData.phi'; infer_instance

lemma InftyChartAlgData.phi'_comp_π : D.phi' C ≫ C.π = Spec.map (CommRingCat.ofHom D.bA) := by
  unfold InftyChartAlgData.phi'
  have h1 : C.e.inv ≫ C.π = projectiveSpaceπ k t := by
    rw [← C.e_comm]; simp [projectiveSpaceπ]
  rw [Category.assoc, Category.assoc, h1, chartAffineAt_comp_π, ← Spec.map_comp]
  rfl

lemma InftyChartAlgData.phi'_mem_range (y : PrimeSpectrum D.A) :
    (D.phi' C).base y ∈ Set.range C.j.base ↔
      D.lam (chartY0 i hi (BaseRing k) * dehomAt (BaseRing k) t i (pencilNormHom k f g t)) ∉
        y.asIdeal := by
  have hinj : Function.Injective C.e.hom.base := (Scheme.Hom.isOpenEmbedding C.e.hom).injective
  have h1 : (D.phi' C).base y ∈ Set.range C.j.base ↔
      C.e.hom.base ((D.phi' C).base y) ∈ Set.range (C.j ≫ C.e.hom).base := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, by simp [← hw]⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, hinj (by simpa using hw)⟩
  rw [h1]
  have h2 : C.e.hom.base ((D.phi' C).base y) =
      (chartAffineAt k t i).base ((Spec.map (CommRingCat.ofHom D.lam)).base y) := by
    unfold InftyChartAlgData.phi'
    have h3 : ∀ z, C.e.hom.base (C.e.inv.base z) = z := fun z => by
      have := Scheme.Hom.comp_apply C.e.inv C.e.hom z
      rw [Iso.inv_hom_id] at this
      simpa using this.symm
    show C.e.hom.base (C.e.inv.base ((chartAffineAt k t i).base
      ((Spec.map (CommRingCat.ofHom D.lam)).base y))) = _
    rw [h3]
  rw [h2]
  have hr : Set.range (C.j ≫ C.e.hom).base = ↑((C.j ≫ C.e.hom).opensRange) := rfl
  rw [hr, C.range_j]
  have hpre := chartAffineAt_preimage_basicOpen k t i (m := 1 + g.natDegree) (by omega)
    (X_zero_mul_pencilNormHom_mem (f := f) (g := g) (t := t))
  have hmem : (chartAffineAt k t i).base ((Spec.map (CommRingCat.ofHom D.lam)).base y) ∈
      (Proj.basicOpen (projGrading k t) (MvPolynomial.X 0 * pencilNormHom k f g t) : Set _) ↔
      (Spec.map (CommRingCat.ofHom D.lam)).base y ∈
        (chartAffineAt k t i ⁻¹ᵁ Proj.basicOpen (projGrading k t)
          (MvPolynomial.X 0 * pencilNormHom k f g t) : Set _) := Iff.rfl
  rw [hmem, hpre, map_mul, dehomAt_X_zero]
  exact Iff.rfl

lemma InftyChartAlgData.mem_V (y : PrimeSpectrum D.A) :
    (Spec.map (CommRingCat.ofHom D.bA)).base y ∈ V := by
  apply D.hbV
  intro hb
  have hu : IsUnit (D.bA D.b) := by
    have h1 : IsUnit (algebraMap (BaseRing k) D.R D.b) := IsLocalization.Away.algebraMap_isUnit _
    have h2 : D.bA D.b = algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A
        (MvPolynomial.C (algebraMap (BaseRing k) D.R D.b)) := by
      simp [InftyChartAlgData.bA, InftyChartAlgData.lam]
    rw [h2]
    exact (h1.map MvPolynomial.C).map _
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb hu)

lemma InftyChartAlgData.mem_V_R (y : PrimeSpectrum D.R) :
    (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) D.R))).base y ∈ V := by
  apply D.hbV
  intro hb
  have h1 : IsUnit (algebraMap (BaseRing k) D.R D.b) := IsLocalization.Away.algebraMap_isUnit _
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb h1)

lemma InftyChartAlgData.range_snd_iff (φ0 : Spec (CommRingCat.of D.A) ⟶ C.Xbar)
    (h : φ0 = D.phi' C) (y : PrimeSpectrum D.A) :
    y ∈ Set.range (pullback.snd C.j φ0).base ↔
      D.lam (chartY0 i hi (BaseRing k) * dehomAt (BaseRing k) t i (pencilNormHom k f g t)) ∉
        y.asIdeal := by
  rw [← D.phi'_mem_range (C := C) y, ← h]
  have := IsOpenImmersion.range_pullbackSnd C.j φ0
  rw [this]
  rfl

lemma InftyChartAlgData.range_torus_iff (y : PrimeSpectrum D.A) :
    (Spec.map (CommRingCat.ofHom D.sig)).base y ∈ Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t)))).base ↔
      D.lam (chartY0 i hi (BaseRing k) * dehomAt (BaseRing k) t i (pencilNormHom k f g t)) ∉
        y.asIdeal := by
  have := PrimeSpectrum.localization_away_comap_range (coordTorus D.R t) (coordProd D.R t)
  have hmem : (Spec.map (CommRingCat.ofHom D.sig)).base y ∈ Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t)))).base ↔
      (PrimeSpectrum.comap D.sig y) ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t))) := Iff.rfl
  rw [hmem, this, D.lam_mem_iff y]
  exact Iff.rfl

/-- Pure algebra: from `N · Y^d = U · (S² · Pd)` with `Y` a unit, extract the square factor and the
parity of the exponent of `Y`. -/
lemma exists_sq_of_mul_pow_eq {G : Type*} [CommRing G] (d : ℕ) (Nq Y U S Pd : G) (hY : IsUnit Y)
    (h : Nq * Y ^ d = U * (S ^ 2 * Pd)) :
    ∃ s : G, (Even d ∧ Nq = U * s ^ 2 * Pd) ∨ (Odd d ∧ Nq = U * s ^ 2 * (Y * Pd)) := by
  obtain ⟨Z, hZ⟩ := hY.exists_right_inv
  have hNq : Nq = U * (S ^ 2 * Pd) * Z ^ d := by
    calc Nq = Nq * (Y * Z) ^ d := by rw [hZ, one_pow, mul_one]
      _ = (Nq * Y ^ d) * Z ^ d := by rw [mul_pow]; ring
      _ = _ := by rw [h]
  rcases Nat.even_or_odd' d with ⟨e, rfl | rfl⟩
  · refine ⟨S * Z ^ e, Or.inl ⟨⟨e, by ring⟩, ?_⟩⟩
    rw [hNq]; ring
  · refine ⟨S * Z ^ (e + 1), Or.inr ⟨⟨e, rfl⟩, ?_⟩⟩
    rw [hNq]
    have : Y * Z = 1 := hZ
    calc U * (S ^ 2 * Pd) * Z ^ (2 * e + 1) = U * (S ^ 2 * Pd) * Z ^ (2 * e + 1) * (Y * Z) := by
          rw [this, mul_one]
      _ = _ := by ring

set_option synthInstance.maxHeartbeats 100000 in
/-- The structure map `B → A` factors through `R → R[z] → A`. -/
theorem InftyChartAlgData.bA_eq_sig_comp (D : InftyChartAlgData (f := f) (g := g) V i hi P) :
    D.bA = (D.sig.comp (algebraMap D.R (MvPolynomial (Fin t) D.R))).comp
      (algebraMap (BaseRing k) D.R) := by
  refine RingHom.ext fun c => ?_
  simp [InftyChartAlgData.bA, InftyChartAlgData.lam, InftyChartAlgData.sig]
  have := D.τ.commutes (algebraMap (BaseRing k) D.R c)
  rw [MvPolynomial.algebraMap_eq] at this
  rw [this, MvPolynomial.algebraMap_eq]

-- Profile: ~7.5s total elaboration, spread over many `rw [appTop_specMap_ΓSpecIso_inv]` (~1.5s), `rw ... at htr` (~1s), `hpe` (~0.6s); no single hot spot; needs ~350k heartbeats.
set_option maxHeartbeats 400000 in
/-- Algebraic chart data around a point at infinity produces a `PencilChartPre`, assuming `2 ≠ 0` in `k`. -/
theorem InftyChartAlgData.nonempty_pencilChartPre (D : InftyChartAlgData (f := f) (g := g) V i hi P)
    (C : PencilCompactification k f g t) (x : ↥(C.π ⁻¹ᵁ V)) (h2 : (2 : k) ≠ 0)
    (hx : (chartAffineAt k t i).base P = C.e.hom.base x.1) : Nonempty (PencilChartPre C V x) := by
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
      D.lam (chartY0 i hi (BaseRing k) * dehomAt (BaseRing k) t i (pencilNormHom k f g t)) ∉
        y.asIdeal := fun y => D.range_snd_iff (C := C) (φW ≫ ι) hφ.symm.symm y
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
  -- compatibility of the two charts on `T`
  have hcomp : (q ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (FibreRing k t) (AffineRing k f g t)))) ≫ chartAffine k t =
      (p ≫ Spec.map (CommRingCat.ofHom D.lam)) ≫ chartAffineAt k t i := by
    have h1 : q ≫ chartJ k f g t = p ≫ Spec.map (CommRingCat.ofHom D.lam) ≫ chartAffineAt k t i := by
      calc q ≫ chartJ k f g t = q ≫ C.j ≫ C.e.hom := by rw [C.j_chart]
        _ = p ≫ (φW ≫ ι) ≫ C.e.hom := by
          rw [← Category.assoc, pullback.condition, Category.assoc]
        _ = p ≫ D.phi' C ≫ C.e.hom := by rw [hφ]
        _ = p ≫ Spec.map (CommRingCat.ofHom D.lam) ≫ chartAffineAt k t i := by
          unfold InftyChartAlgData.phi'; simp
    simpa [chartJ] using h1
  have hhom : pencilNormHom k f g t ∈ projGrading k t g.natDegree :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (pencilNormHom_isHomogeneous k f g t)
  have hN0 : dehom (BaseRing k) t (pencilNormHom k f g t) = pencilNorm k f g t := by
    rw [dehom_eq_aeval]; exact pencilNormHom_dehomogenize k f g t
  have htr := appTop_dehom_mul_pow k t i hi _ _ hcomp hhom
  rw [hN0] at htr
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at htr
  rw [appTop_specMap_ΓSpecIso_inv, appTop_specMap_ΓSpecIso_inv D.lam (chartY0 i hi _),
    appTop_specMap_ΓSpecIso_inv D.lam (dehomAt (BaseRing k) t i _)] at htr
  rw [D.lam_chartY0, D.lam_norm, prod_X_pow_eq D.K D.m] at htr
  simp only [map_mul, map_pow] at htr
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
  have hcu : IsUnit (Scheme.Hom.appTop p ((Scheme.ΓSpecIso (CommRingCat.of D.A)).inv
      (D.sig (coordProd D.R t)))) := by
    have h1 : IsUnit (Scheme.Hom.appTop e ((Scheme.ΓSpecIso (CommRingCat.of (coordTorus D.R t))).inv
        (algebraMap (MvPolynomial (Fin t) D.R) (coordTorus D.R t) (coordProd D.R t)))) :=
      ((isUnit_coordProd D.R t).map _).map _
    rwa [hpe] at h1
  rw [D.sig_coordProd] at hcu
  simp only [map_mul] at hcu
  have hY : IsUnit (Scheme.Hom.appTop p ((Scheme.ΓSpecIso (CommRingCat.of D.A)).inv
      (D.sig (MvPolynomial.X D.i0)))) :=
    (IsUnit.mul_iff.1 (IsUnit.mul_iff.1 hcu).2).1
  have hNu : IsUnit (Scheme.Hom.appTop q ((Scheme.ΓSpecIso (CommRingCat.of (AffineRing k f g t))).inv
        (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t)))) :=
    ((isUnit_pencilNorm k f g t).map _).map _
  have hnat_bA := D.bA_eq_sig_comp
  have mk : ∀ (I : Finset (Fin t)) (s : Γ(T, ⊤)),
      Scheme.Hom.appTop q ((Scheme.ΓSpecIso (CommRingCat.of (AffineRing k f g t))).inv
        (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t))) =
      Scheme.Hom.appTop p ((Scheme.ΓSpecIso (CommRingCat.of D.A)).inv
        (algebraMap (MvPolynomial {j : Fin (t + 1) // j ≠ i} D.R) D.A D.u₀)) * s ^ 2 *
      Scheme.Hom.appTop p ((Scheme.ΓSpecIso (CommRingCat.of D.A)).inv
        (D.sig (coordProdOn D.R t I))) → Nonempty (PencilChartPre C V x) := by
    intro I s hsI
    have hsu : IsUnit s := by
      rw [hsI] at hNu
      have h3 := (isUnit_of_mul_isUnit_left hNu)
      exact (isUnit_pow_iff two_ne_zero).1 (isUnit_of_mul_isUnit_right h3)
    refine ⟨⟨D.R, t, D.A, ?_, φW, Spec.map (CommRingCat.ofHom D.sig), ρ, ?_, ?_, T, q, p, e,
      IsPullback.of_hasPullback _ _, hPB, I, D.isUnit_u₀.unit, hsu.unit, ?_⟩⟩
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
      show C.e.inv.base ((chartAffineAt k t i).base ((Spec.map (CommRingCat.ofHom D.lam)).base q0)) = _
      rw [e2, hx, h3]; rfl
    · -- comm
      rw [← cancel_mono V.ι]
      have lhs : φW ≫ C.π ∣_ V ≫ V.ι = Spec.map (CommRingCat.ofHom D.bA) := by
        rw [morphismRestrict_ι, ← Category.assoc, hφ, D.phi'_comp_π]
      rw [Category.assoc, lhs, Category.assoc, Category.assoc, hρ, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      rw [hnat_bA]; rfl
    · rw [hsI, hpe]
      rfl
  obtain ⟨s, hs⟩ := exists_sq_of_mul_pow_eq g.natDegree _ _ _ _ _ hY htr
  have hodd : D.i0 ∉ D.K.filter (fun l => Odd (D.m l)) := fun h => D.hi0K (Finset.mem_filter.1 h).1
  rcases hs with ⟨-, hs⟩ | ⟨-, hs⟩
  · refine mk (D.K.filter (fun l => Odd (D.m l))) s ?_
    rw [hs]
  · refine mk (insert D.i0 (D.K.filter (fun l => Odd (D.m l)))) s ?_
    rw [hs, coordProdOn, Finset.prod_insert hodd]
    simp only [map_mul]

end InftyGeo

end InftyChartGeometry

variable {k f g t} in
/-- **Affine SNC charts, away from `H_∞`** (case `x₀(x) ≠ 0` of `exists_pencilChartPre`): `x` lies in the
standard chart `D₊(x₀) = 𝔸^t_B` with coordinates `h_i`, where `N = ∏_α ℓ_α`,
`ℓ_α = c₁ f(α) + c₂ α^t + Σ_i h_{i+1} α^i` (`g` squarefree, `k` algebraically closed). Let `I = {α | ℓ_α(x) = 0}`;
`|I| ≤ t` by goodness of `V` (`evalLM_surjective`), so the `ℓ_α` (`α ∈ I`) extend to a basis of linear forms
in `h` over `R = B_b` (`b` ∈ `B` with `π x ∈ D(b) ⊆ V`); the associated linear change of variables
`σ : R[h] ≃ R[z]` composed with a shift of the extra coordinates `y_j ↦ y_j + a_j` (`a_j ∈ k`, `k` infinite so
`y_j(x) ≠ 0`) and the localisation `A = R[h]_{∏ y_j ∏_{β ∉ I} ℓ_β}` gives `W = Spec A → 𝔸^t_R` an open
immersion with `ψ = σ`, `T = D(N)`, `N = (∏_{β∉I} ℓ_β) · ∏_{α∈I} z_α` with the first factor `u ∈ Aˣ`, `s = 1`,
and the ramification set `I` the `α`-coordinates (`C.I = I`). Needs the identification of `T` as a pullback
(`IsPullback`) along the open immersions `Spec A → D₊(x₀) ⊂ Xbar`. -/
theorem exists_pencilChartPre_affine [IsAlgClosed k] (hg : g.Monic) (h2 : (2 : k) ≠ 0)
    (C : PencilCompactification k f g t)
    (V : (pencilBase k).Opens) (hV : IsGoodOpen k f g t V) (x : ↥(C.π ⁻¹ᵁ V))
    (hx0 : (C.e.hom.base x.1) ∈ Proj.basicOpen (projGrading k t) (MvPolynomial.X 0)) :
    Nonempty (PencilChartPre C V x) := by
  have hrange : C.e.hom.base x.1 ∈ Set.range (chartAffine k t).base := by
    have hiso : IsIso (CommRingCat.ofHom (chartEquiv (BaseRing k) t).toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (chartEquiv (BaseRing k) t).bijective
    have := Proj.opensRange_awayι (projGrading k t) (MvPolynomial.X 0)
      (X_zero_mem_gr _ _) one_pos
    have hsurj : Function.Surjective (Spec.map (CommRingCat.ofHom (chartEquiv (BaseRing k) t).toRingHom)).base :=
      (Scheme.Hom.homeomorph (Spec.map (CommRingCat.ofHom (chartEquiv (BaseRing k) t).toRingHom))).surjective
    have e1 : Set.range (chartAffine k t).base = Set.range (Proj.awayι (projGrading k t) (MvPolynomial.X 0)
        (X_zero_mem_gr _ _) one_pos).base := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨w', rfl⟩ := hsurj w
        exact ⟨w', rfl⟩
    rw [e1, show Set.range (Proj.awayι (projGrading k t) (MvPolynomial.X 0)
        (X_zero_mem_gr _ _) one_pos).base = ↑(Proj.awayι (projGrading k t) (MvPolynomial.X 0)
        (X_zero_mem_gr _ _) one_pos).opensRange from rfl, this]
    exact hx0
  obtain ⟨P, hP⟩ := hrange
  have hPV : PrimeSpectrum.comap (algebraMap (BaseRing k) (FibreRing k t)) P ∈ V := by
    have h1 : C.π.base x.1 = (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (FibreRing k t)))).base P := by
      have a1 := congrArg (fun F : C.Xbar ⟶ pencilBase k => F.base x.1) C.e_comm
      have a2 := congrArg (fun F : Spec (CommRingCat.of (FibreRing k t)) ⟶ pencilBase k => F.base P)
        (chartAffine_comp_π k t)
      simp only [Scheme.Hom.comp_apply] at a1 a2
      rw [← a1, ← a2, ← hP]
    have h2 : C.π.base x.1 ∈ V := x.2
    rw [h1] at h2
    exact h2
  obtain ⟨D⟩ := exists_affineChartAlgData hg V hV P hPV
  exact D.nonempty_pencilChartPre C x h2 hP

variable {k f g t} in
/-- **Affine SNC charts at `H_∞`** (case `x₀(x) = 0` of `exists_pencilChartPre`): `x` lies in some standard
chart `D₊(x_i)`, `i ≠ 0`, with coordinates `y_0 = x₀/x_i`, `y_j = x_j/x_i`; there `𝒰 = D(y₀ N_i)` with
`N_i = N^h(·, x_i := 1)` and `N = N_i · y₀^{-d}` (`d = deg g`, `N^h` homogeneous of degree `d`).
The algebra (`exists_inftyChartAlgData`) gives the datum `InftyChartAlgData`, from which
`InftyChartAlgData.nonempty_pencilChartPre` builds the chart: `N = u · s² · ∏_{α∈I} z_α` with
`s = y₀^{-⌈d/2⌉} · ∏ z^{m/2}` and `I = {odd multiplicity} ∪ {y₀ if d odd}`. -/
theorem exists_pencilChartPre_infty [IsAlgClosed k] (hg : g.Monic) (h2 : (2 : k) ≠ 0)
    (C : PencilCompactification k f g t)
    (V : (pencilBase k).Opens) (hV : IsGoodOpen k f g t V) (x : ↥(C.π ⁻¹ᵁ V))
    (hx0 : ¬ (C.e.hom.base x.1) ∈ Proj.basicOpen (projGrading k t) (MvPolynomial.X 0)) :
    Nonempty (PencilChartPre C V x) := by
  obtain ⟨j, hj⟩ := exists_X_notMem_asHomogeneousIdeal k t (C.e.hom.base x.1)
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hx0 ((Proj.mem_basicOpen _ _ _).2 hj)
  have hmem : C.e.hom.base x.1 ∈ ((chartAffineAt k t j).opensRange : Set _) := by
    rw [chartAffineAt_opensRange]; exact (Proj.mem_basicOpen _ _ _).2 hj
  obtain ⟨P, hP⟩ := hmem
  have hy0 : chartY0 j hj0 (BaseRing k) ∈ P.asIdeal := by
    by_contra hy
    apply hx0
    have hpre := chartAffineAt_preimage_basicOpen k t j one_pos (X_zero_mem_gr (BaseRing k) t)
    have : P ∈ (chartAffineAt k t j ⁻¹ᵁ Proj.basicOpen (projGrading k t) (MvPolynomial.X 0) :
        Set _) := by
      rw [hpre]
      show dehomAt (BaseRing k) t j (MvPolynomial.X 0) ∉ P.asIdeal
      rw [dehomAt_X_zero]; exact hy
    rw [← hP]
    exact this
  have hPV : PrimeSpectrum.comap (algebraMap (BaseRing k) (ChartPoly k t j)) P ∈ V := by
    have h1 : C.π.base x.1 = (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (ChartPoly k t j)))).base P := by
      have a1 := congrArg (fun F : C.Xbar ⟶ pencilBase k => F.base x.1) C.e_comm
      have a2 := congrArg (fun F : Spec (CommRingCat.of (ChartPoly k t j)) ⟶ pencilBase k => F.base P)
        (chartAffineAt_comp_π k t j)
      simp only [Scheme.Hom.comp_apply, projectiveSpaceπ] at a1 a2
      rw [← a1, ← a2, ← hP]
    have h2' : C.π.base x.1 ∈ V := x.2
    rw [h1] at h2'
    exact h2'
  obtain ⟨D⟩ := exists_inftyChartAlgData hg V j hj0 P hy0 hPV
  exact D.nonempty_pencilChartPre C x h2 hP

variable {k f g t} in
/-- **Affine SNC charts with unit multiplier (the geometric core of Lemma 2.4).** At `x` in `π⁻¹V` (`V` good)
there is an étale `Spec A → π⁻¹V` through `x` with an étale `ψ : Spec A → 𝔸^r_R` (`Spec R ⊂ V` open affine) in
which `φ⁻¹(𝒰) = ψ⁻¹(𝔾_m^r)` and `N = u · x₁ ⋯ x_r` for a unit `u ∈ A`, times a square unit `s²` (the even-multiplicity factors); `I` = the boundary components
through `x` with odd multiplicity (`H_α` always, `H_∞` iff `deg g` odd): the forms `(h, c) ↦ c₁ f(α) + h(α) +
c₂ α^t` for the boundary components `α ∈ I ∋ x` are independent (`Pencil/Linear.lean`), so complete them to
étale coordinates (Jacobian criterion); the remaining factors of the norm are units near `x`. -/
theorem exists_pencilChartPre [IsAlgClosed k] (hg : g.Monic) (h2 : (2 : k) ≠ 0)
    (C : PencilCompactification k f g t)
    (V : (pencilBase k).Opens) (hV : IsGoodOpen k f g t V) (x : ↥(C.π ⁻¹ᵁ V)) :
    Nonempty (PencilChartPre C V x) := by
  by_cases hx0 : (C.e.hom.base x.1) ∈ Proj.basicOpen (projGrading k t) (MvPolynomial.X 0)
  · exact exists_pencilChartPre_affine hg h2 C V hV x hx0
  · exact exists_pencilChartPre_infty hg h2 C V hV x hx0

/-- **Existence of SNC charts (Lemma 2.4 + étale coordinates).** At `x` in the boundary with components `I`
(`c.I` = those boundary components through `x` with odd multiplicity: `H_α` always as `g` is squarefree,
`H_∞` iff `deg g` is odd),
the forms `(h, c) ↦ c₁ f(α) + h(α) + c₂ α^t` (`α ∈ I`) are independent over `V` (`Pencil/Linear.lean`,
`exists_goodOpen`, `exists_finset_lines_goodLocus`); they give étale coordinates `W → 𝔸^r_V` in which the
boundary is a union of coordinate hyperplanes, and after a further étale extraction of a square root the
norm is `u² x₁ ⋯ x_r`. -/
theorem exists_pencilChart [IsAlgClosed k] (hg : g.Monic) (h2 : (2 : k) ≠ 0)
    (C : PencilCompactification k f g t)
    (V : (pencilBase k).Opens) (hV : IsGoodOpen k f g t V) (x : ↥(C.π ⁻¹ᵁ V)) :
    Nonempty (PencilChart C V x) := by
  obtain ⟨c⟩ := exists_pencilChartPre hg h2 C V hV x
  exact c.nonempty_pencilChart

/-- **Identification of the pullback to a chart.** For an SNC chart, `φ⁻¹ ι⁻¹ K ≅ ψ⁻¹ K₀`, where `K₀ = j_! L`
is the coordinate model on `𝔸^r_R`. Proof sketch: both sides are extensions by zero of the same sheaf from
`T` (`T → W` open immersion, pullback of `IsExtensionByZero` along étale/pullback squares: stalks of `φ⁻¹K`
at `w` are stalks of `K` at `φ w`; on `T`, `q⁻¹ L_G = L_{q⁻¹G}`, `q⁻¹G = u² e⁻¹(x₁⋯x_r)` and
`L_{u² G'} ≅ L_{G'}` via `Y ↦ uY`), then uniqueness of extension by zero. -/
theorem nonempty_pullback_chart_iso [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (C : PencilCompactification k f g t) (K : smallEtaleDerivedCategory C.Xbar)
    (hK : IsExtensionByZero C.j K
      (kummerSheafComplex (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t)) ℓ))
    (V : (pencilBase k).Opens) (x : ↥(C.π ⁻¹ᵁ V)) (c : PencilChart C V x)
    (K0 : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin c.r) c.R))))
    (hK0 : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin c.r) c.R) (coordTorus c.R c.r)))) K0
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin c.r) c.R) (coordTorus c.R c.r)
        (coordProdOn c.R c.r c.I)) ℓ)) :
    Nonempty ((smallEtaleDerivedPullbackAb c.φ).obj ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K) ≅
      (smallEtaleDerivedPullbackAb c.ψ).obj K0) := by
  haveI : IsOpenImmersion c.p := MorphismProperty.of_isPullback (P := @IsOpenImmersion) c.isPullback_q
    inferInstance
  have hA := isExtensionByZero_pullback C.j (c.φ ≫ (C.π ⁻¹ᵁ V).ι) c.p c.q c.isPullback_q hK
  have hB := isExtensionByZero_pullback _ c.ψ c.p c.e c.isPullback_e hK0
  obtain ⟨eL⟩ := nonempty_pullback_kummerSheafComplex_iso ℓ
    (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t))
    (algebraMap (MvPolynomial (Fin c.r) c.R) (coordTorus c.R c.r) (coordProdOn c.R c.r c.I)) c.q c.e c.u
    c.norm_eq
  obtain ⟨eU⟩ := nonempty_iso_of_isExtensionByZero c.p (hA.congr_right eL) hB
  exact ⟨((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso c.φ
    (C.π ⁻¹ᵁ V).ι)).app K) ≪≫ eU⟩

/-- **ULA from an SNC chart.** Given a chart, `φ⁻¹ι⁻¹K` is the pullback along the étale `ψ` of the coordinate
model `j_!(cover_* Λ)` for `x₁ ⋯ x_r` (Kummer sheaves of `u² G` and `G` agree via `Y ↦ uY`; pullback of an
extension by zero along an étale map is the extension by zero of the pullback), so the claim follows from
`ula_coordinate_model`, ULA of the composition with the open immersion `ρ`, and étale pullback of ULA. -/
theorem ula_of_pencilChart [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (h2 : (2 : k) ≠ 0) (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : k))
    (C : PencilCompactification k f g t) (K : smallEtaleDerivedCategory C.Xbar)
    (hK : IsExtensionByZero C.j K
      (kummerSheafComplex (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t)) ℓ))
    (V : (pencilBase k).Opens) (x : ↥(C.π ⁻¹ᵁ V)) (c : PencilChart C V x) :
    IsUniversallyLocallyAcyclicRelative (c.φ ≫ C.π ∣_ V)
      ((smallEtaleDerivedPullbackAb c.φ).obj ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K)) := by
  obtain ⟨K0, hK0⟩ : ∃ K0, IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin c.r) c.R) (coordTorus c.R c.r)))) K0
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin c.r) c.R) (coordTorus c.R c.r)
        (coordProdOn c.R c.r c.I)) ℓ) :=
    ⟨_, isExtensionByZero_derivedExtensionByZeroAb _ _⟩
  obtain ⟨e⟩ := nonempty_pullback_chart_iso k f g t ℓ hℓ2 C K hK V x c K0 hK0
  -- ring maps: `ℓ` and `2` are units in `R`
  let σ : k →+* c.R :=
    ((Scheme.ΓSpecIso (CommRingCat.of c.R)).hom.hom.comp
      ((Scheme.Hom.appTop (c.ρ ≫ V.ι : Spec (CommRingCat.of c.R) ⟶ pencilBase k)).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (BaseRing k))).inv.hom)).comp (algebraMap k (BaseRing k))
  have hℓR : IsUnit (ℓ : c.R) := by simpa using hℓ.map σ
  have h2R : IsUnit (2 : c.R) := by
    have : IsUnit (2 : k) := (Ne.isUnit h2)
    simpa [map_ofNat] using this.map σ
  have hcm := ula_coordinate_model_on c.R c.r c.I ℓ hℓ2 hℓR h2R K0 hK0
  have h1 := isUniversallyLocallyAcyclicRelative_comp_isOpenImmersion _ c.ρ K0 hcm
  have h3 := isUniversallyLocallyAcyclicRelative_comp_etale c.ψ _ K0 h1
  rw [c.comm]
  exact (isUniversallyLocallyAcyclicRelative_congr_iso _ e).2 h3

/-- **Étale-local ULA for the pencil (SNC charts, Lemmas 2.4 + 2.5).** Every point of `π⁻¹V` has an étale
neighbourhood `φ : W → π⁻¹V` over which the (pulled back) morphism `W → V` is ULA relative to `φ⁻¹ K`. -/
theorem pencil_local_isUniversallyLocallyAcyclicRelative [IsAlgClosed k] (hg : g.Monic) (h2 : (2 : k) ≠ 0)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : k))
    (C : PencilCompactification k f g t) (K : smallEtaleDerivedCategory C.Xbar)
    (hK : IsExtensionByZero C.j K
      (kummerSheafComplex (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t)) ℓ))
    (V : (pencilBase k).Opens) (hV : IsGoodOpen k f g t V) (x : ↥(C.π ⁻¹ᵁ V)) :
    ∃ (W : Scheme.{u}) (φ : W ⟶ (C.π ⁻¹ᵁ V).toScheme) (_ : Etale φ), x ∈ Set.range φ.base ∧
      IsUniversallyLocallyAcyclicRelative (φ ≫ C.π ∣_ V)
        ((smallEtaleDerivedPullbackAb φ).obj ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K)) := by
  obtain ⟨c⟩ := exists_pencilChart k f g t hg h2 C V hV x
  exact ⟨c.W, c.φ, inferInstance, c.mem_range, ula_of_pencilChart k f g t ℓ h2 hℓ2 hℓ C K hK V x c⟩

/-- **Lemmas 2.4 + 2.5 (ULA).** Let `k` be algebraically closed of characteristic `≠ 2, ℓ`, `C` the standard
compactification `ℙ^t_B` of the pencil, `K = j_!(cover_* Λ)`. Over the good open `V = B°`, the proper morphism
`π : ℙ^t_V → V` is universally locally acyclic relative to `K|_{ℙ^t_V}`.

Sub-steps: (SNC) relative simple normal crossings from `exists_finset_lines_goodLocus` and the linear algebra of
Lemma 2.4; (charts) étale-local coordinates in which `K` is the external product of Kummer sheaves;
`ula_coordinate_model`; `ula_of_etale_cover`. -/
theorem pencil_isUniversallyLocallyAcyclicRelative [IsAlgClosed k] (hg : g.Monic) (h2 : (2 : k) ≠ 0)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : k))
    (C : PencilCompactification k f g t) (K : smallEtaleDerivedCategory C.Xbar)
    (hK : IsExtensionByZero C.j K
      (kummerSheafComplex (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t)) ℓ))
    (V : (pencilBase k).Opens) (hV : IsGoodOpen k f g t V) :
    IsUniversallyLocallyAcyclicRelative (C.π ∣_ V)
      ((smallEtaleDerivedPullbackAb (C.π ⁻¹ᵁ V).ι).obj K) := by
  choose W φ hφ hx h using
    pencil_local_isUniversallyLocallyAcyclicRelative k f g t hg h2 ℓ hℓ2 hℓ C K hK V hV
  exact ula_of_etale_cover (C.π ∣_ V) _ W φ (fun x => ⟨x, hx x⟩) h

end Pencil

end ChowlaDraft.Pencil
