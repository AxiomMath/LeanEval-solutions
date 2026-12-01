module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Coords
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineFubiniDefs
public import StacksFrontier.RingTheory.GradedAlgebra.Proj.ChartHeight
public import Mathlib.RingTheory.Nullstellensatz

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Density of good rational points on a codimension one point of `ℙᵐ` (Pn-level bridge)

Let `k = k̄`, `Bad ⊆ k^{m+1}` a cone with `closureDim Bad ≤ m - 1`, and `G ⊆ ℙᵐ` containing every
rational point having a coordinate vector outside `Bad`.  Then for every point `y` of coheight `1`
of `ℙᵐ = Proj k[X₀,…,X_m]`, the points of `closure {y}` lying in `G` are dense in `closure {y}`
(`pn_dense_good`).

Proof: if not, a basic open `D₊(P) ∋ y` misses them; every rational point of `closure {y} ∩ D₊(P)`
is then bad.  Rational points of `closure {y}` are dense in the cone over `V₊(𝔭_y)`
(`ideal_le_of_dense`, a relative version of `dense_cone_of_dense_points`), so the vanishing ideal of
`Bad` lies in `𝔭_y`, whence `dim k[X]/𝔭_y ≤ closureDim Bad`; but `dim k[X]/𝔭_y = m`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron MvPolynomial

universe u

namespace KLOS.Ji

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {k : Type u} [Field k] {m : ℕ}

local notation "𝒜" => homogeneousSubmodule (Fin (m + 1)) k
local notation "AA" => MvPolynomial (Fin (m + 1)) k

/-- The homogeneous prime ideal of a point of `ℙᵐ = Proj k[X]`. -/
def Pn.ideal (y : Pn k m) : HomogeneousIdeal 𝒜 :=
  (show ProjectiveSpectrum 𝒜 from y).asHomogeneousIdeal

theorem mem_basicOpen_iff (y : Pn k m) (R : AA) :
    y ∈ (Proj.basicOpen 𝒜 R : Set (Pn k m)) ↔ R ∉ (Pn.ideal y).toIdeal := Iff.rfl

theorem Pn.isPrime (y : Pn k m) : (Pn.ideal y).toIdeal.IsPrime :=
  (show ProjectiveSpectrum 𝒜 from y).isPrime

/-- Nullstellensatz-type statement: for a finite type `k`-algebra `B` over an algebraically closed
field `k`, a prime `q` and `b ∉ q`, there is a `k`-point `B → k` killing `q` and not `b`. -/
theorem exists_ringHom_ker_le_of_finiteType {B : Type*} [CommRing B] [IsAlgClosed k] (r : k →+* B)
    (hr : r.FiniteType) (q : Ideal B) [q.IsPrime] (b : B) (hb : b ∉ q) :
    ∃ φ : B →+* k, φ.comp r = RingHom.id k ∧ (∀ x ∈ q, φ x = 0) ∧ φ b ≠ 0 := by
  algebraize [r]
  have hFT : Algebra.FiniteType k B := hr
  have hC : Algebra.FiniteType k (B ⧸ q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k q) (Ideal.Quotient.mkₐ_surjective k q)
  have hJ : IsJacobsonRing (B ⧸ q) := isJacobsonRing_of_finiteType (A := k)
  have hb0 : Ideal.Quotient.mk q b ≠ 0 := fun h => hb (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hbot : (⊥ : Ideal (B ⧸ q)).jacobson = ⊥ :=
    hJ.out (inferInstance : (⊥ : Ideal (B ⧸ q)).IsPrime).isRadical
  obtain ⟨M, hM, hbM⟩ : ∃ M : Ideal (B ⧸ q), M.IsMaximal ∧ Ideal.Quotient.mk q b ∉ M := by
    by_contra! h
    apply hb0
    rw [← Ideal.mem_bot, ← hbot, Ideal.jacobson, Submodule.mem_sInf]
    exact fun J hJ' => h J hJ'.2
  have hF : Algebra.FiniteType k ((B ⧸ q) ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k M) (Ideal.Quotient.mkₐ_surjective k M)
  letI : Field ((B ⧸ q) ⧸ M) := Ideal.Quotient.field M
  have hfin : Module.Finite k ((B ⧸ q) ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  have hbij : Function.Bijective (algebraMap k ((B ⧸ q) ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := RingEquiv.ofBijective _ hbij
  let ψ : B →+* ((B ⧸ q) ⧸ M) := (Ideal.Quotient.mk M).comp (Ideal.Quotient.mk q)
  refine ⟨(e.symm : ((B ⧸ q) ⧸ M) →+* k).comp ψ, ?_, ?_, ?_⟩
  · ext a
    change e.symm (ψ (r a)) = a
    exact e.symm_apply_eq.2 rfl
  · intro x hx
    simp [ψ, (Ideal.Quotient.eq_zero_iff_mem.2 hx)]
  · intro h
    have h' := e.symm.injective (h.trans (map_zero e.symm).symm)
    exact hbM (Ideal.Quotient.eq_zero_iff_mem.1 h')

theorem Theta_surjective (j : Fin (m + 1)) : Function.Surjective (Theta (k := k) j) := by
  intro x
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (X_mem (k := k) j) x
  have ha' : a ∈ 𝒜 n := by simpa using ha
  refine ⟨a, ?_⟩
  rw [Theta_eq j a ha']
  apply HomogeneousLocalization.val_injective
  simp [chartElt, HomogeneousLocalization.Away.val_mk]

theorem Theta_comp_C (j : Fin (m + 1)) : (Theta (k := k) j).comp C = rK j := by
  ext a; simp [Theta]

theorem rK_finiteType (j : Fin (m + 1)) : (rK (k := k) j).FiniteType := by
  rw [← Theta_comp_C]
  exact RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ (Theta_surjective j))
    (RingHom.finiteType_algebraMap.mpr inferInstance : (algebraMap k AA).FiniteType)

/-- **(S1)** For `k = k̄`, a point `y ∈ D₊(R)` of `ℙᵐ` has a rational point of `closure {y}`
in `D₊(R)` (Nullstellensatz on the chart `D₊(X_j) ∋ y`, whose coordinate ring is a finite type
`k`-algebra, applied to the domain `A₍X_j₎ / 𝔮_y`). -/
theorem exists_ratPt_mem_closure_basicOpen [IsAlgClosed k] (y : Pn k m) {d : ℕ} (R : AA)
    (hR : R ∈ 𝒜 d) (hy : y ∈ (Proj.basicOpen 𝒜 R : Set (Pn k m))) :
    ∃ u : RatPt (Pn.toSpec k m), u.1.base default ∈ closure {y} ∧
      u.1.base default ∈ (Proj.basicOpen 𝒜 R : Set (Pn k m)) := by
  obtain ⟨j, hj⟩ : ∃ j, y ∈ (Proj.basicOpen 𝒜 (X j : AA) : Set (Pn k m)) := by
    have := Proj.iSup_basicOpen_eq_top 𝒜 (X : Fin (m + 1) → AA) irrelevant_le_span_X
    have hx' : y ∈ (⊤ : (Pn k m).Opens) := trivial
    rw [← this] at hx'
    simpa [TopologicalSpace.Opens.mem_iSup] using hx'
  have hf := X_mem (k := k) j
  have hrange : y ∈ Set.range (Proj.awayι 𝒜 (X j : AA) hf one_pos).base := by
    have := congrArg (fun U : (Pn k m).Opens => (U : Set (Pn k m)))
      (Proj.opensRange_awayι 𝒜 (X j : AA) hf one_pos)
    simp only [Scheme.Hom.coe_opensRange] at this
    rw [this]; exact hj
  obtain ⟨q, rfl⟩ := hrange
  have hq := (awayι_mem_basicOpen_iff 𝒜 hf q R hR).1 hy
  haveI := q.isPrime
  obtain ⟨φ, hφ, hφq, hφb⟩ :=
    exists_ringHom_ker_le_of_finiteType (rK j) (rK_finiteType j) q.asIdeal _ hq
  have hsec : ∀ a : k, φ (rK j a) = a := fun a => congrArg (fun f => f a) hφ
  let u : Spec (CommRingCat.of k) ⟶ Pn k m :=
    Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι 𝒜 (X j : AA) hf one_pos
  have hu : u ≫ Pn.toSpec k m = 𝟙 _ := by
    unfold u Pn.toSpec KLOS.LeanEvalDefs.projToSpec
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc 𝒜 (X j : AA) hf one_pos,
      ← Spec.map_comp, ← Spec.map_comp]
    refine (congrArg Spec.map ?_).trans (Spec.map_id _)
    ext a
    exact hsec a
  refine ⟨⟨u, hu⟩, ?_, ?_⟩
  · rw [← specializes_iff_mem_closure]
    refine Specializes.map ?_ (Proj.awayι 𝒜 (X j : AA) hf one_pos).continuous
    refine (PrimeSpectrum.le_iff_specializes _ _).1 ?_
    intro x hx
    change φ x = 0
    exact hφq x hx
  · refine (awayι_mem_basicOpen_iff 𝒜 hf _ R hR).2 ?_
    change _ ∉ Ideal.comap φ (default : Spec (CommRingCat.of k)).asIdeal
    have hy0 : (default : Spec (CommRingCat.of k)).asIdeal = ⊥ :=
      @Ideal.eq_bot_of_prime _ _ _ (default : Spec (CommRingCat.of k)).isPrime
    rw [Ideal.mem_comap, hy0, Ideal.mem_bot]
    exact hφb

/-- **(S2)** For a point `y` of coheight one of `ℙᵐ` (i.e. a height one point) the quotient of
`k[X₀,…,X_m]` by the homogeneous prime of `y` has Krull dimension `m`.  (Height of `𝔭` = height of
the chart prime = `coheight y` by `Stacks.GradedLaurent.height_eq_height_under_away_of_isNoetherianRing`
and `idealHeight_eq_coheight`; then the dimension formula
`Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_add_eq_ringKrullDim`.) -/
theorem ringKrullDim_quotient_eq_of_coheight_eq_one (y : Pn k m) (hy : Order.coheight y = 1) :
    ringKrullDim (AA ⧸ (Pn.ideal y).toIdeal) = (m : WithBot ℕ∞) := by
  haveI := Pn.isPrime y
  obtain ⟨j, hj⟩ : ∃ j, (X j : AA) ∉ (Pn.ideal y).toIdeal := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show ProjectiveSpectrum 𝒜 from y).not_irrelevant_le fun a ha =>
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)) (irrelevant_le_span_X ha)
  have hf : (X j : AA) ∈ 𝒜 1 := by
    simpa using MvPolynomial.isHomogeneous_X k j
  have hheight : (Pn.ideal y).toIdeal.height = 1 := by
    have h1 := Stacks.GradedLaurent.height_eq_height_under_away_of_isNoetherianRing 𝒜 hf
      (Pn.ideal y).isHomogeneous hj
    rw [h1]
    set U := Proj.basicOpen 𝒜 (X j : AA) with hU
    let θ := Proj.basicOpenIsoSpec 𝒜 (X j : AA) hf one_pos
    let x : U := ⟨y, hj⟩
    let q := θ.hom.base x
    have hq : ((Pn.ideal y).toIdeal.map (algebraMap AA (Localization.Away (X j : AA)))).under
        (HomogeneousLocalization.Away 𝒜 (X j : AA)) = q.asIdeal := by
      have h3 : q = (ProjectiveSpectrum.Proj.toSpec 𝒜 (X j : AA)).base x := rfl
      rw [h3]
      refine Eq.trans ?_
        (congrArg PrimeSpectrum.asIdeal (ProjectiveSpectrum.Proj.toSpec_base_apply_eq 𝒜 x)).symm
      rfl
    have hqy : (Proj.awayι 𝒜 (X j : AA) hf one_pos).base q = y := by
      change (U.ι.base (θ.inv.base (θ.hom.base x))) = y
      have e : θ.inv.base (θ.hom.base x) = x := by
        first
        | exact ConcreteCategory.congr_hom θ.hom_inv_id x
        | exact (Scheme.homeoOfIso θ).symm_apply_apply x
        | simp [← Scheme.Hom.comp_apply]
      rw [e]
      rfl
    rw [hq]
    rw [AlgebraicGeometry.idealHeight_eq_coheight]
    rw [← hy, ← hqy]
    exact (AlgebraicGeometry.coheight_eq_of_isOpenImmersion (Proj.awayι 𝒜 (X j : AA) hf one_pos)).symm
  have h2 := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_add_eq_ringKrullDim k AA (Pn.ideal y).toIdeal hheight
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing] at h2
  rw [ringKrullDim_eq_zero_of_field] at h2
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.card_fin] at h2
  generalize ringKrullDim (AA ⧸ (Pn.ideal y).toIdeal) = d at h2 ⊢
  induction d using WithBot.recBotCoe with
  | bot =>
    exfalso
    rw [WithBot.bot_add, zero_add] at h2
    first
      | exact (WithBot.bot_lt_coe ((m + 1 : ℕ) : ℕ∞)).ne (h2.trans (WithBot.coe_natCast _).symm)
      | exact (WithBot.bot_lt_coe ((m + 1 : ℕ) : ℕ∞)).ne h2
      | exact absurd h2 (by simp)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have h3 : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) = (((m + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        rw [zero_add] at h2
        exact_mod_cast h2
      have h4 := WithBot.coe_injective h3
      simp at h4
      exact absurd h4 (by rw [← Nat.cast_one, ← Nat.cast_add]; exact ENat.top_ne_coe _)
    | coe d =>
      simp only [zero_add, Nat.cast_one] at h2
      norm_cast at h2 ⊢
      omega

/-- The polynomial coordinates of a linear map `(ι → k) →ₗ (κ → k)`. -/
noncomputable def pbVar {ι κ : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → k) →ₗ[k] (κ → k))
    (i : κ) : MvPolynomial ι k :=
  ∑ j, MvPolynomial.C (f (Pi.single j 1) i) * MvPolynomial.X j

theorem eval_pbVar {ι κ : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → k) →ₗ[k] (κ → k))
    (i : κ) (s : ι → k) : MvPolynomial.eval s (pbVar f i) = f s i := by
  have h : s = ∑ j, s j • (Pi.single j (1 : k) : ι → k) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  simp [pbVar, map_sum, Finset.sum_apply, mul_comm]

theorem bind₁_pbVar {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι → k) →ₗ[k] (κ → k)) (g : (κ → k) →ₗ[k] (μ → k)) (i : μ) :
    MvPolynomial.bind₁ (pbVar f) (pbVar g i) = pbVar (g ∘ₗ f) i := by
  simp only [pbVar, map_sum, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
  simp_rw [Finset.mul_sum, LinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : f (Pi.single j 1) = ∑ l, f (Pi.single j 1) l • (Pi.single l (1 : k) : κ → k) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, 
    ← mul_assoc, ← Finset.sum_mul]
  simp [mul_comm, Finset.sum_mul, mul_assoc]

theorem bind₁_pbVar_id {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    pbVar (LinearMap.id : (ι → k) →ₗ[k] (ι → k)) i = MvPolynomial.X i := by
  simp [pbVar, Pi.single_apply]

/-- **(S3)** If every polynomial vanishing on `S ⊆ k^{m+1}` lies in an ideal `J`, then
`dim k[X]/J ≤ closureDim S` (change of basis between the standard coordinates and
`Module.finBasis`). -/
theorem ringKrullDim_quotient_le_closureDim (S : Set (Fin (m + 1) → k)) (J : Ideal AA)
    (hJ : ∀ P : AA, (∀ c ∈ S, eval c P = 0) → P ∈ J) :
    ringKrullDim (AA ⧸ J) ≤ closureDim (k := k) (T := Fin (m + 1) → k) S := by
  classical
  set E := (Module.finBasis k (Fin (m + 1) → k)).equivFun with hE
  have hcoords : ∀ s, KLOS.Bertini.coords (k := k) s = E s := fun s => rfl
  let φ : MvPolynomial (Fin (Module.finrank k (Fin (m + 1) → k))) k →ₐ[k] AA :=
    bind₁ (pbVar E.toLinearMap)
  let ψ : AA →ₐ[k] MvPolynomial (Fin (Module.finrank k (Fin (m + 1) → k))) k :=
    bind₁ (pbVar E.symm.toLinearMap)
  have hφψ : ∀ p, φ (ψ p) = p := by
    intro p
    have : φ.comp ψ = AlgHom.id k AA := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp only [AlgHom.comp_apply, φ, ψ, bind₁_X_right, AlgHom.id_apply]
      rw [bind₁_pbVar]
      have : E.symm.toLinearMap ∘ₗ E.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [this, bind₁_pbVar_id]
    exact congrArg (fun f => f p) this
  have hmem : ∀ Q ∈ MvPolynomial.vanishingIdeal k (KLOS.Bertini.coords (k := k) '' S), φ Q ∈ J := by
    intro Q hQ
    refine hJ _ fun c hc => ?_
    have : eval c (φ Q) = eval (E c) Q := by
      have h := aeval_bind₁ (S := k) c (pbVar E.toLinearMap) Q
      change eval c (bind₁ _ Q) = _
      have h2 : (fun i => (aeval c) (pbVar (E.toLinearMap) i)) = E c := by
        funext i
        exact eval_pbVar _ _ _
      rw [h2] at h
      exact h
    rw [this, ← hcoords]
    exact (MvPolynomial.mem_vanishingIdeal_iff.1 hQ) _ ⟨c, hc, rfl⟩
  let F := Ideal.Quotient.lift (MvPolynomial.vanishingIdeal k (KLOS.Bertini.coords (k := k) '' S))
    ((Ideal.Quotient.mk J).comp φ.toRingHom) (fun Q hQ => by
      simpa using Ideal.Quotient.eq_zero_iff_mem.2 (hmem Q hQ))
  refine ringKrullDim_le_of_surjective F ?_
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ (ψ p), by simp [F, hφψ]⟩

theorem range_subset_iff_default {X : Scheme.{u}} (g : Spec (CommRingCat.of k) ⟶ X) (S : Set X) :
    Set.range g.base ⊆ S ↔ g.base default ∈ S := by
  refine ⟨fun h => h ⟨default, rfl⟩, ?_⟩
  rintro h _ ⟨z, rfl⟩
  rw [Subsingleton.elim z default]
  exact h

/-- **Relative density of the cone** (a version of `dense_cone_of_dense_points`): if the rational
points `u` with all coordinate vectors in `Bad` meet every `D₊(R)`, `R` homogeneous outside the
homogeneous prime `𝔭`, then every polynomial vanishing on the cone `Bad` lies in `𝔭`. -/
theorem mem_of_vanishing_on_bad [Infinite k] (𝔭 : HomogeneousIdeal 𝒜) (Bad : Set (Fin (m + 1) → k))
    (hcone : ∀ c ∈ Bad, ∀ l : k, l ≠ 0 → l • c ∈ Bad)
    (hD : ∀ (d : ℕ) (R : AA), R ∈ 𝒜 d → R ∉ 𝔭.toIdeal →
      ∃ u : RatPt (Pn.toSpec k m), (∀ c, c ≠ 0 → IsCoordsOf c u → c ∈ Bad) ∧
        u.1.base default ∈ (Proj.basicOpen 𝒜 R : Set (Pn k m)))
    (Q : AA) (hQ : ∀ c ∈ Bad, eval c Q = 0) : Q ∈ 𝔭.toIdeal := by
  classical
  by_contra hQ𝔭
  obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d Q ∉ 𝔭.toIdeal := by
    by_contra! h
    exact hQ𝔭 (by
      rw [← sum_homogeneousComponent Q]
      exact Ideal.sum_mem _ fun e _ => h e)
  set R := homogeneousComponent d Q with hR
  have hRmem : R ∈ 𝒜 d := homogeneousComponent_mem d Q
  have hR0 : R ≠ 0 := fun h => hd (h ▸ Ideal.zero_mem _)
  obtain ⟨u, hu, hmem⟩ := hD d R hRmem hd
  obtain ⟨c₀, hc₀, hcoords⟩ := exists_coords u
  have hRc : eval c₀ R ≠ 0 :=
    (hcoords d ⟨R, hRmem⟩).1 ((range_subset_iff_default _ _).2 hmem)
  have hc₀B : c₀ ∈ Bad := hu c₀ hc₀ hcoords
  obtain ⟨F, hF, hFeval⟩ := exists_poly_line c₀ Q d hR0 hRc
  have hFX : F * Polynomial.X ≠ 0 :=
    mul_ne_zero (fun h => hF (by simp [h])) Polynomial.X_ne_zero
  obtain ⟨l, hl⟩ : ∃ l : k, (F * Polynomial.X).eval l ≠ 0 := by
    by_contra! h
    exact hFX (Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
      (f := fun x : k => x) Function.injective_id h))
  rw [Polynomial.eval_mul, Polynomial.eval_X] at hl
  have h1 := hQ (l • c₀) (hcone c₀ hc₀B l (right_ne_zero_of_mul hl))
  rw [← hFeval] at h1
  exact left_ne_zero_of_mul hl h1

theorem not_le_of_closureDim (a : WithBot ℕ∞) (h : a + 2 ≤ ((m + 1 : ℕ) : WithBot ℕ∞)) :
    ¬ ((m : ℕ) : WithBot ℕ∞) ≤ a := by
  intro hle
  induction a using WithBot.recBotCoe with
  | bot => simp at hle
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 2 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) by norm_cast, ← WithBot.coe_add]
        simp
      rw [this] at h
      have h' : (⊤ : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
      simp at h'
    | coe a =>
      have h1 : (m : ℕ∞) ≤ a := by exact_mod_cast hle
      have h2 : ((a : ℕ∞) + 2 : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by
        have : ((a : ℕ∞) : WithBot ℕ∞) + 2 = (((a : ℕ∞) + 2 : ℕ∞) : WithBot ℕ∞) := by
          norm_cast
        rw [this] at h
        exact_mod_cast h
      have h1' : m ≤ a := by exact_mod_cast h1
      have h2' : a + 2 ≤ m + 1 := by exact_mod_cast h2
      omega

/-- **Pn-level bridge.** -/
theorem pn_dense_good [IsAlgClosed k] (Bad : Set (Fin (m + 1) → k))
    (hcone : ∀ c ∈ Bad, ∀ l : k, l ≠ 0 → l • c ∈ Bad)
    (hdim : closureDim (k := k) (T := Fin (m + 1) → k) Bad + 2 ≤ ((m + 1 : ℕ) : WithBot ℕ∞))
    (G : Set (Pn k m))
    (hG : ∀ (u : RatPt (Pn.toSpec k m)) (c : Fin (m + 1) → k), c ≠ 0 → IsCoordsOf c u →
      c ∉ Bad → u.1.base default ∈ G)
    (y : Pn k m) (hy : Order.coheight y = 1) :
    y ∈ closure {z | z ∈ closure {y} ∧ z ∈ G} := by
  by_contra hny
  have hopen : IsOpen (closure {z | z ∈ closure {y} ∧ z ∈ G})ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨_, ⟨P, rfl⟩, hyP, hPsub⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
    (Proj.isBasis_basicOpen 𝒜)
    (show y ∈ (⟨_, hopen⟩ : TopologicalSpace.Opens (Pn k m)) from hny)
  have hyP' : y ∈ Proj.basicOpen 𝒜 P := hyP
  rw [Proj.basicOpen_eq_iSup_proj, TopologicalSpace.Opens.mem_iSup] at hyP'
  obtain ⟨e, hye⟩ := hyP'
  have hP'mem : GradedRing.proj 𝒜 e P ∈ 𝒜 e := (DirectSum.decompose 𝒜 P e).2
  have hP'sub : ∀ z ∈ (Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 e P) : Set (Pn k m)),
      z ∉ closure {z | z ∈ closure {y} ∧ z ∈ G} := by
    intro z hz
    have : z ∈ Proj.basicOpen 𝒜 P := by
      rw [Proj.basicOpen_eq_iSup_proj]; exact TopologicalSpace.Opens.mem_iSup.2 ⟨e, hz⟩
    exact hPsub this
  have hD : ∀ (d : ℕ) (R : AA), R ∈ 𝒜 d → R ∉ (Pn.ideal y).toIdeal →
      ∃ u : RatPt (Pn.toSpec k m), (∀ c, c ≠ 0 → IsCoordsOf c u → c ∈ Bad) ∧
        u.1.base default ∈ (Proj.basicOpen 𝒜 R : Set (Pn k m)) := by
    intro d R hR hR𝔭
    have hRP : R * GradedRing.proj 𝒜 e P ∈ 𝒜 (d + e) := SetLike.mul_mem_graded hR hP'mem
    have hyRP : y ∈ (Proj.basicOpen 𝒜 (R * GradedRing.proj 𝒜 e P) : Set (Pn k m)) := by
      rw [mem_basicOpen_iff]
      intro h
      rcases (Pn.isPrime y).mem_or_mem h with h | h
      · exact hR𝔭 h
      · exact (mem_basicOpen_iff y _).1 hye h
    obtain ⟨u, hu1, hu2⟩ := exists_ratPt_mem_closure_basicOpen y _ hRP hyRP
    have hu2' : u.1.base default ∈ Proj.basicOpen 𝒜 (R * GradedRing.proj 𝒜 e P) := hu2
    rw [Proj.basicOpen_mul] at hu2'
    refine ⟨u, ?_, hu2'.1⟩
    intro c hc hcu
    by_contra hcB
    exact hP'sub _ hu2'.2 (subset_closure ⟨hu1, hG u c hc hcu hcB⟩)
  have h1 := ringKrullDim_quotient_le_closureDim Bad (Pn.ideal y).toIdeal
    fun Q hQ => mem_of_vanishing_on_bad (Pn.ideal y) Bad hcone hD Q hQ
  rw [ringKrullDim_quotient_eq_of_coheight_eq_one y hy] at h1
  exact not_le_of_closureDim _ hdim h1

end

end KLOS.Ji
end
