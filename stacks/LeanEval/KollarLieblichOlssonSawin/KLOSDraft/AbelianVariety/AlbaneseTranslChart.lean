module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseTransl

set_option maxSynthPendingDepth 3

/-!
# The translation action on the standard chart `D₊(x₀)`
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct HomogeneousIdeal
  HomogeneousLocalization

universe u

namespace KLOS.AV.Transl

attribute [local instance] MvPolynomial.gradedAlgebra

section General

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- `awayι_comp_map` when the image `f s` is only propositionally equal to the chart element. -/
theorem exists_awayι_comp_map (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤
      (HomogeneousIdeal.irrelevant 𝒜).map f) {i : ℕ} (hi : 0 < i) (s : A) (hs : s ∈ 𝒜 i)
    (t : B) (hst : f s = t) (ht : t ∈ ℬ i) :
    ∃ φ : Away 𝒜 s →+* Away ℬ t,
      Proj.awayι ℬ t ht hi ≫ Proj.map f hf =
        Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι 𝒜 s hs hi ∧
      ∀ (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • i)),
        φ (Away.mk 𝒜 hs n x hx) = Away.mk ℬ ht n (f x) (f.map_mem hx) := by
  subst hst
  exact ⟨Away.map f s, Proj.awayι_comp_map f hf hi s hs, fun n x hx => Away.map_mk f s hs n x hx⟩

end General

section Chart

variable (K : Type u) [Field K] (m : ℕ)

/-- The variable `x₀`. -/
abbrev x0 : P K m := MvPolynomial.X 0

theorem x0_mem : x0 K m ∈ G K m 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K m 0

/-- `1 ⊗ x₀`. -/
abbrev x0' : B K m := 1 ⊗ₜ[K] x0 K m

theorem x0'_mem : x0' K m ∈ Gr K m 1 :=
  Stacks.ProjBaseChange.tmul_one_mem (G K m) (S K m) (x0_mem K m)

/-- The chart ring `K[x]_{(x₀)}`. -/
abbrev C := Away (G K m) (x0 K m)

/-- The chart ring `(S ⊗ K[x])_{(1 ⊗ x₀)}`. -/
abbrev C' := Away (Gr K m) (x0' K m)

/-- The chart `Spec K[x]_{(x₀)} ⟶ ℙᵐ_K`. -/
def uC : Spec (CommRingCat.of (C K m)) ⟶ X0 K m :=
  Proj.awayι (G K m) (x0 K m) (x0_mem K m) one_pos

/-- The chart `Spec (S ⊗ K[x])_{(1 ⊗ x₀)} ⟶ ℙᵐ_S`. -/
def uC' : Spec (CommRingCat.of (C' K m)) ⟶ P0 K m :=
  Proj.awayι (Gr K m) (x0' K m) (x0'_mem K m) one_pos

/-- The base change map of charts. -/
def iota : C K m →+* C' K m := Stacks.ProjBaseChange.awayMap (G K m) (S K m) (x0 K m)

theorem uC'_pr : uC' K m ≫ pr K m = Spec.map (CommRingCat.ofHom (iota K m)) ≫ uC K m :=
  Proj.awayι_comp_map (Stacks.ProjBaseChange.includeRight (G K m) (S K m))
    (Stacks.ProjBaseChange.irrelevant_le_map (G K m) (S K m)) one_pos (x0 K m) (x0_mem K m)

theorem exists_phi : ∃ φ : C K m →+* C' K m,
    uC' K m ≫ act K m = Spec.map (CommRingCat.ofHom φ) ≫ uC K m ∧
      ∀ (n : ℕ) (x : P K m) (hx : x ∈ G K m (n • 1)),
        φ (Away.mk (G K m) (x0_mem K m) n x hx) =
          Away.mk (Gr K m) (x0'_mem K m) n (ψg K m x) ((ψg K m).map_mem hx) :=
  exists_awayι_comp_map (ψg K m) (irrelevant_le_map_ψg K m) one_pos (x0 K m) (x0_mem K m)
    (x0' K m) (by rw [ψg_apply]; simp [ψ0, img]; rfl) (x0'_mem K m)

end Chart

section Alg

variable (K : Type u) [Field K] (m : ℕ)

/-- The homomorphism `φ` of charts induced by the translation. -/
def phi : C K m →+* C' K m := Classical.choose (exists_phi K m)

theorem uC'_act : uC' K m ≫ act K m = Spec.map (CommRingCat.ofHom (phi K m)) ≫ uC K m :=
  (Classical.choose_spec (exists_phi K m)).1

theorem phi_mk (n : ℕ) (x : P K m) (hx : x ∈ G K m (n • 1)) :
    phi K m (Away.mk (G K m) (x0_mem K m) n x hx) =
      Away.mk (Gr K m) (x0'_mem K m) n (ψg K m x) ((ψg K m).map_mem hx) :=
  (Classical.choose_spec (exists_phi K m)).2 n x hx

/-- The structure map `S → (S ⊗ K[x])_{(1 ⊗ x₀)}`. -/
def sC : S K m →+* C' K m :=
  (algebraMap (Gr K m 0) (C' K m)).comp (algebraMap (S K m) (Gr K m 0))

theorem phi_chartCoord (j : {j : Fin (m + 1) // j ≠ 0}) :
    phi K m (Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord K m 0 j) =
      iota K m (Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord K m 0 j) +
        sC K m (MvPolynomial.X j) := by
  unfold Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord
  rw [phi_mk, iota, Stacks.ProjBaseChange.awayMap_mk]
  apply HomogeneousLocalization.val_injective
  have hs : (sC K m (MvPolynomial.X j)).val =
      Localization.mk ((MvPolynomial.X j : S K m) ⊗ₜ[K] (1 : P K m)) 1 := rfl
  rw [HomogeneousLocalization.val_add, hs, Away.val_mk, Away.val_mk, Localization.add_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  rw [ψg_apply, ψ0, MvPolynomial.aeval_X, img, dif_neg j.2]
  simp only [xx, x0', pow_one, one_smul, OneMemClass.coe_one, one_mul, mul_one,
    Submonoid.coe_mul, Submonoid.mk_mul_mk]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [add_comm (1 ⊗ₜ[K] (MvPolynomial.X (R := K) j.1))]

end Alg

section Sigma

variable (K : Type u) [Field K] (m : ℕ)

/-- The structure map `K → K[x]_{(x₀)}`. -/
def kC : K →+* C K m := Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway K m 0

/-- The homomorphism `S → K[x]_{(x₀)}`, `aⱼ ↦ -xⱼ/x₀`. -/
def nu : S K m →+* C K m :=
  MvPolynomial.eval₂Hom (kC K m) fun j => -Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord K m 0 j

theorem nu_comp : (nu K m).comp (algebraMap K (S K m)) = kC K m := by
  ext c
  simp [nu, MvPolynomial.algebraMap_eq]

theorem uC_hX : uC K m ≫ hX K m =
    Spec.map (CommRingCat.ofHom (nu K m)) ≫ hY K m := by
  rw [uC, hX, hY, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
  have := congr($(nu_comp K m) c)
  simpa [kC, Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway,
    HomogeneousLocalization.algebraMap_eq] using this.symm

end Sigma

section Sigma2

variable (K : Type u) [Field K] (m : ℕ)

/-- The section `Spec K[x]_{(x₀)} ⟶ ℙᵐ_S` over `a = -x/x₀` lying over the chart inclusion. -/
def sigmaP : Spec (CommRingCat.of (C K m)) ⟶ P0 K m :=
  (isPullback_pr K m).lift (uC K m) (Spec.map (CommRingCat.ofHom (nu K m))) (uC_hX K m)

@[simp] theorem sigmaP_pr : sigmaP K m ≫ pr K m = uC K m :=
  (isPullback_pr K m).lift_fst _ _ _

@[simp] theorem sigmaP_p1 : sigmaP K m ≫ p1 K m = Spec.map (CommRingCat.ofHom (nu K m)) :=
  (isPullback_pr K m).lift_snd _ _ _

theorem uC'_p1 : uC' K m ≫ p1 K m = Spec.map (CommRingCat.ofHom (sC K m)) := by
  rw [uC', p1, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

/-- The lift of `sigmaP` to the chart of `ℙᵐ_S`. -/
def sigmaHat : Spec (CommRingCat.of (C K m)) ⟶ Spec (CommRingCat.of (C' K m)) :=
  (Stacks.ProjBaseChange.isPullback_awayι_map (G K m) (S K m) (x0_mem K m) one_pos).lift
    (𝟙 _) (sigmaP K m) (by rw [Category.id_comp]; exact (sigmaP_pr K m).symm)

@[simp] theorem sigmaHat_iota :
    sigmaHat K m ≫ Spec.map (CommRingCat.ofHom (iota K m)) = 𝟙 _ :=
  (Stacks.ProjBaseChange.isPullback_awayι_map (G K m) (S K m) (x0_mem K m) one_pos).lift_fst _ _ _

@[simp] theorem sigmaHat_uC' : sigmaHat K m ≫ uC' K m = sigmaP K m :=
  (Stacks.ProjBaseChange.isPullback_awayι_map (G K m) (S K m) (x0_mem K m) one_pos).lift_snd _ _ _

/-- The ring map `σ̃ : (S ⊗ K[x])_{(1 ⊗ x₀)} → K[x]_{(x₀)}`. -/
def sigmaTilde : C' K m →+* C K m := (Spec.preimage (sigmaHat K m)).hom

theorem spec_sigmaTilde : Spec.map (CommRingCat.ofHom (sigmaTilde K m)) = sigmaHat K m :=
  Spec.map_preimage _

theorem sigmaTilde_iota (c : C K m) : sigmaTilde K m (iota K m c) = c := by
  have : Spec.map (CommRingCat.ofHom ((sigmaTilde K m).comp (iota K m))) =
      Spec.map (CommRingCat.ofHom (RingHom.id (C K m))) := by
    rw [show CommRingCat.ofHom ((sigmaTilde K m).comp (iota K m)) =
      CommRingCat.ofHom (iota K m) ≫ CommRingCat.ofHom (sigmaTilde K m) from rfl,
      Spec.map_comp, spec_sigmaTilde, sigmaHat_iota]
    exact (Spec.map_id _).symm
  exact congr($(Spec.map_injective this).hom c)

theorem sigmaTilde_sC (a : S K m) : sigmaTilde K m (sC K m a) = nu K m a := by
  have : Spec.map (CommRingCat.ofHom ((sigmaTilde K m).comp (sC K m))) =
      Spec.map (CommRingCat.ofHom (nu K m)) := by
    rw [show CommRingCat.ofHom ((sigmaTilde K m).comp (sC K m)) =
      CommRingCat.ofHom (sC K m) ≫ CommRingCat.ofHom (sigmaTilde K m) from rfl,
      Spec.map_comp, spec_sigmaTilde, ← uC'_p1, ← Category.assoc, sigmaHat_uC', sigmaP_p1]
  exact congr($(Spec.map_injective this).hom a)

end Sigma2

section Rho

variable (K : Type u) [Field K] (m : ℕ)

open Stacks.AlgebraicGeometry.ProjPolyChart in
/-- The composite `σ̃ ∘ φ : K[x]_{(x₀)} → K[x]_{(x₀)}`. -/
def rhoAll : C K m →+* C K m := (sigmaTilde K m).comp (phi K m)

theorem rhoAll_chartCoord (j : {j : Fin (m + 1) // j ≠ 0}) :
    rhoAll K m (Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord K m 0 j) = 0 := by
  simp only [rhoAll, RingHom.comp_apply, phi_chartCoord, map_add, sigmaTilde_iota, sigmaTilde_sC]
  simp [nu]

theorem rhoAll_kC (c : K) : rhoAll K m (kC K m c) = kC K m c := by
  simp only [rhoAll, RingHom.comp_apply]
  have h0 : kC K m c = Away.mk (G K m) (x0_mem K m) 0
      (MvPolynomial.C c) (Stacks.AlgebraicGeometry.ProjPolyChart.C_mem_zero K m c) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.coeffToAway_eq_mk K m 0 c
  have h1 : phi K m (kC K m c) = iota K m (kC K m c) := by
    rw [h0, phi_mk, iota, Stacks.ProjBaseChange.awayMap_mk]
    congr 1
    rw [ψg_apply, ψ0, MvPolynomial.aeval_C]
    simp [Algebra.TensorProduct.algebraMap_apply', MvPolynomial.algebraMap_eq]
    rw [MvPolynomial.C_eq_smul_one (R := K) (σ := {j : Fin (m + 1) // j ≠ 0}),
      TensorProduct.smul_tmul, ← MvPolynomial.C_eq_smul_one]
  rw [h1, sigmaTilde_iota]

/-- The evaluation `K[x]_{(x₀)} → K` at the origin of the chart. -/
def chi0 : C K m →+* K :=
  (MvPolynomial.aeval (fun _ => (0 : K))).toRingHom.comp
    (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0).symm.toRingHom

theorem rhoAll_eq : rhoAll K m = (kC K m).comp (chi0 K m) := by
  have hE : ∀ p, (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0) p =
      Stacks.AlgebraicGeometry.ProjPolyChart.chartHom K m 0 p := fun p => rfl
  have hchi : ∀ p, chi0 K m ((Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0) p) =
      MvPolynomial.aeval (fun _ => (0 : K)) p := fun p => by
    show MvPolynomial.aeval (fun _ => (0 : K))
      ((Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0).symm
        ((Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0) p)) = _
    rw [RingEquiv.symm_apply_apply]
  refine RingHom.ext fun c => ?_
  obtain ⟨p, rfl⟩ := (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0).surjective c
  have : (rhoAll K m).comp (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0).toRingHom =
      ((kC K m).comp (chi0 K m)).comp
        (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · show rhoAll K m (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0 (MvPolynomial.C r)) =
        kC K m (chi0 K m (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0
          (MvPolynomial.C r)))
      rw [hchi, hE, Stacks.AlgebraicGeometry.ProjPolyChart.chartHom_C]
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      exact rhoAll_kC K m r
    · show rhoAll K m (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0 (MvPolynomial.X j)) =
        kC K m (chi0 K m (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv K m 0
          (MvPolynomial.X j)))
      rw [hchi, hE, Stacks.AlgebraicGeometry.ProjPolyChart.chartHom_X, rhoAll_chartCoord]
      simp
  exact congr($this p)

end Rho

section Const

variable (K : Type u) [Field K] (m : ℕ)

/-- **Invariance under translation forces constancy on the chart `D₊(x₀)`.** -/
theorem chart_const {T : Scheme.{u}} (g0 : X0 K m ⟶ T) (hinv : act K m ≫ g0 = pr K m ≫ g0) :
    uC K m ≫ g0 = Spec.map (CommRingCat.ofHom (kC K m)) ≫
      Spec.map (CommRingCat.ofHom (chi0 K m)) ≫ uC K m ≫ g0 := by
  have h1 : Spec.map (CommRingCat.ofHom (phi K m)) ≫ uC K m ≫ g0 =
      Spec.map (CommRingCat.ofHom (iota K m)) ≫ uC K m ≫ g0 := by
    rw [← Category.assoc, ← uC'_act, ← Category.assoc, ← uC'_pr, Category.assoc, Category.assoc,
      hinv]
  have h2 := congrArg (fun f => sigmaHat K m ≫ f) h1
  simp only [← Category.assoc, sigmaHat_iota, Category.id_comp] at h2
  have h3 : sigmaHat K m ≫ Spec.map (CommRingCat.ofHom (phi K m)) =
      Spec.map (CommRingCat.ofHom (kC K m)) ≫ Spec.map (CommRingCat.ofHom (chi0 K m)) := by
    rw [← spec_sigmaTilde, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext ?_)
    exact rhoAll_eq K m
  rw [h3] at h2
  simpa using h2.symm

end Const

end KLOS.AV.Transl

end
