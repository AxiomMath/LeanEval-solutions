module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The principal open `D₊(X₀ P) ⊂ ℙ^t` as `Spec K[x][1/P(1,x)]`

For `P ∈ K[X₀,…,X_t]` homogeneous of degree `r`, the degree-zero homogeneous localization
`K[X]_{(X₀ P)}` is isomorphic as a `K`-algebra to `K[x₁,…,x_t][1/dehom P]`, where `dehom` sets
`X₀ = 1`, `X_{j+1} = x_j` (`projChartEquiv`).  The proof follows the strategy of
`Stacks.SymmetricAway.chartAlgEquiv` (AxiomMath/Stacks).
-/

@[expose] public section

universe u

open MvPolynomial HomogeneousLocalization

namespace ChowlaDraft.ProjChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {t r : ℕ}

/-- Dehomogenisation `X₀ ↦ 1`, `X_{j+1} ↦ x_j`. -/
noncomputable def dehom (K : Type u) [Field K] (t : ℕ) :
    MvPolynomial (Fin (t + 1)) K →ₐ[K] MvPolynomial (Fin t) K :=
  MvPolynomial.aeval (Fin.cases 1 (fun j => X j))

@[simp] lemma dehom_X_zero : dehom K t (X 0) = 1 := by simp [dehom]
@[simp] lemma dehom_X_succ (j : Fin t) : dehom K t (X j.succ) = X j := by simp [dehom]

lemma X_mem (i : Fin (t + 1)) : (X i : MvPolynomial (Fin (t + 1)) K) ∈
    homogeneousSubmodule (Fin (t + 1)) K 1 :=
  (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X K i)

section
variable {P : MvPolynomial (Fin (t + 1)) K} (hP : P ∈ homogeneousSubmodule (Fin (t + 1)) K r)

include hP in
lemma F_mem : (X 0 * P : MvPolynomial (Fin (t + 1)) K) ∈
    homogeneousSubmodule (Fin (t + 1)) K (r + 1) := by
  have := SetLike.mul_mem_graded (X_mem (K := K) (t := t) 0) hP
  exact (by omega : 1 + r = r + 1) ▸ this

/-- The localisation of `K[X]` away from `F = X₀ P`. -/
abbrev Lc (P : MvPolynomial (Fin (t + 1)) K) := Localization.Away (X 0 * P)

/-- `u = 1/X₀ = P/F` in the localisation. -/
noncomputable def u (P : MvPolynomial (Fin (t + 1)) K) : Lc P :=
  algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) P *
    IsLocalization.Away.invSelf (X 0 * P)

lemma algebraMap_X0_mul_u : algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) (X 0) * u P = 1 := by
  rw [u, ← mul_assoc, ← map_mul]
  exact IsLocalization.Away.mul_invSelf _

/-- `X_j ↦ X_j / X₀`. -/
noncomputable def fracHom (P : MvPolynomial (Fin (t + 1)) K) :
    MvPolynomial (Fin (t + 1)) K →ₐ[K] Lc P :=
  MvPolynomial.aeval fun j => algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) (X j) * u P

private lemma algebraMap_C_away (c : K) :
    algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) (C c) = algebraMap K _ c := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (t + 1)) K) _ c, algebraMap_eq]

lemma fracHom_monomial (d : Fin (t + 1) →₀ ℕ) (c : K) :
    fracHom P (monomial d c) =
      algebraMap (MvPolynomial (Fin (t + 1)) K) _ (monomial d c) * u P ^ d.degree := by
  rw [fracHom, aeval_monomial, monomial_eq, map_mul, map_finsuppProd,
    algebraMap_C_away, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => by rw [mul_pow, map_pow]

lemma fracHom_eq_of_mem (n : ℕ) (p : MvPolynomial (Fin (t + 1)) K)
    (hp : p ∈ homogeneousSubmodule (Fin (t + 1)) K n) :
    fracHom P p = algebraMap (MvPolynomial (Fin (t + 1)) K) _ p * u P ^ n := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d.degree = n := by
    by_contra hne
    exact (mem_support_iff.mp hd) (((mem_homogeneousSubmodule _ _).1 hp).coeff_eq_zero hne)
  rw [fracHom_monomial, hdeg]

/-- `x_j ↦ X_{j+1}/X₀` on the affine side. -/
noncomputable def gHom (P : MvPolynomial (Fin (t + 1)) K) : MvPolynomial (Fin t) K →ₐ[K] Lc P :=
  MvPolynomial.aeval fun j => algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) (X j.succ) * u P

lemma fracHom_eq_comp : fracHom P = (gHom P).comp (dehom K t) := by
  refine MvPolynomial.algHom_ext fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [fracHom, algebraMap_X0_mul_u]
  · simp [fracHom, gHom]


/-- The degree-zero homogeneous localisation at `F = X₀ P`. -/
abbrev Rc (P : MvPolynomial (Fin (t + 1)) K) :=
  Away (homogeneousSubmodule (Fin (t + 1)) K) (X 0 * P)

/-- The fraction `p / F ^ n`. -/
noncomputable def mkR (n : ℕ) (p : MvPolynomial (Fin (t + 1)) K)
    (hp : p ∈ homogeneousSubmodule (Fin (t + 1)) K (n * (r + 1))) : Rc P :=
  Away.mk _ (F_mem hP) n p (by simpa using hp)

lemma val_mkR (n : ℕ) (p : MvPolynomial (Fin (t + 1)) K)
    (hp : p ∈ homogeneousSubmodule (Fin (t + 1)) K (n * (r + 1))) :
    (mkR hP n p hp).val = Localization.mk p ⟨(X 0 * P) ^ n, by use n⟩ := rfl

lemma mk_eq_mul (n : ℕ) (p : MvPolynomial (Fin (t + 1)) K) :
    (Localization.mk p ⟨(X 0 * P) ^ n, by use n⟩ : Lc P) =
      algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) p *
        IsLocalization.Away.invSelf (X 0 * P) ^ n := by
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  change _ = _ * algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) ((X 0 * P) ^ n)
  rw [map_pow, mul_assoc, ← mul_pow, mul_comm _ (algebraMap _ _ _),
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

/-- The constants `K → K[X]_{(F)}`. -/
noncomputable def cK (P : MvPolynomial (Fin (t + 1)) K) : K →+* Rc P :=
  (fromZeroRingHom (homogeneousSubmodule (Fin (t + 1)) K) _).comp
    (algebraMap K (homogeneousSubmodule (Fin (t + 1)) K 0))

lemma val_cK (c : K) : (cK P c).val = algebraMap K (Lc P) c := by
  have : (cK P c).val = Localization.mk (C c : MvPolynomial (Fin (t + 1)) K) 1 := rfl
  rw [this, Localization.mk_one_eq_algebraMap, algebraMap_C_away]

include hP in
lemma XP_mem (j : Fin (t + 1)) : (X j * P : MvPolynomial (Fin (t + 1)) K) ∈
    homogeneousSubmodule (Fin (t + 1)) K (1 * (r + 1)) := by
  have := SetLike.mul_mem_graded (X_mem (K := K) (t := t) j) hP
  exact (by omega : 1 + r = 1 * (r + 1)) ▸ this

/-- `x_j ↦ X_{j+1} P / F`, the map from the affine coordinate ring to the chart. -/
noncomputable def toR : MvPolynomial (Fin t) K →+* Rc P :=
  MvPolynomial.eval₂Hom (cK P) fun j => mkR hP 1 (X j.succ * P) (XP_mem hP _)

lemma val_toR (q : MvPolynomial (Fin t) K) : (toR hP q).val = gHom P q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [toR, val_cK, gHom]
  | add p q hp hq => rw [map_add, val_add, hp, hq, map_add]
  | mul_X p j ih =>
    rw [map_mul, val_mul, ih, map_mul]
    congr 1
    simp only [toR, eval₂Hom_X']
    rw [val_mkR, mk_eq_mul, pow_one]
    simp only [gHom, aeval_X, u, map_mul]
    ring


include hP in
lemma val_toR_dehom : (toR hP (dehom K t P)).val =
    algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) P * u P ^ r := by
  rw [val_toR, ← AlgHom.comp_apply, ← fracHom_eq_comp, fracHom_eq_of_mem r P hP]

lemma X0_pow_mem : (X 0 ^ (r + 1) : MvPolynomial (Fin (t + 1)) K) ∈
    homogeneousSubmodule (Fin (t + 1)) K (1 * (r + 1)) := by
  rw [one_mul, mem_homogeneousSubmodule]
  simpa using (isHomogeneous_X K (0 : Fin (t + 1))).pow (r + 1)

lemma algebraMap_F_mul_invSelf :
    algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) P *
      algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) (X 0) *
        IsLocalization.Away.invSelf (X 0 * P) = 1 := by
  have := IsLocalization.Away.mul_invSelf (S := Lc P) (X 0 * P)
  rw [map_mul] at this
  linear_combination this

include hP in
lemma isUnit_toR : IsUnit (toR hP (dehom K t P)) := by
  refine IsUnit.of_mul_eq_one (mkR hP 1 (X 0 ^ (r + 1)) X0_pow_mem) ?_
  apply HomogeneousLocalization.val_injective
  rw [val_mul, val_toR_dehom hP, val_one, val_mkR, mk_eq_mul, pow_one, map_pow]
  have h1 := algebraMap_X0_mul_u (P := P)
  have h2 := algebraMap_F_mul_invSelf (P := P)
  have hpow : u P ^ r * algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) (X 0) ^ r = 1 := by
    rw [← mul_pow, (mul_comm _ _).trans h1, one_pow]
  linear_combination
    (algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) P *
      algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) (X 0) *
        IsLocalization.Away.invSelf (X 0 * P)) * hpow + h2

/-- The localisation of the polynomial ring `K[x₁,…,x_t]` away from `dehom P`. -/
abbrev La (P : MvPolynomial (Fin (t + 1)) K) := Localization.Away (dehom K t P)

/-- The map `K[x][1/G] → K[X]_{(F)}`. -/
noncomputable def phi (hP : P ∈ homogeneousSubmodule (Fin (t + 1)) K r) : La P →+* Rc P :=
  Localization.awayLift (toR hP) (dehom K t P) (isUnit_toR hP)

lemma dehom_F : dehom K t (X 0 * P) = dehom K t P := by simp

lemma unit_dehom_F : IsUnit (((algebraMap (MvPolynomial (Fin t) K) (La P)).comp
    (dehom K t).toRingHom) (X 0 * P)) := by
  simpa [dehom_F] using IsLocalization.Away.algebraMap_isUnit (S := La P) (dehom K t P)

/-- The inverse map: dehomogenisation. -/
noncomputable def psi (P : MvPolynomial (Fin (t + 1)) K) : Rc P →+* La P :=
  (Localization.awayLift ((algebraMap (MvPolynomial (Fin t) K) (La P)).comp
    (dehom K t).toRingHom) (X 0 * P) unit_dehom_F).comp
    (algebraMap (Rc P) (Lc P))

lemma psi_mkR (n : ℕ) (a : MvPolynomial (Fin (t + 1)) K)
    (ha : a ∈ homogeneousSubmodule (Fin (t + 1)) K (n * (r + 1))) :
    psi P (mkR hP n a ha) = algebraMap (MvPolynomial (Fin t) K) (La P) (dehom K t a) *
      IsLocalization.Away.invSelf (dehom K t P) ^ n := by
  have hv : ((algebraMap (MvPolynomial (Fin t) K) (La P)).comp
      (dehom K t).toRingHom) (X 0 * P) * IsLocalization.Away.invSelf (dehom K t P) = 1 := by
    simpa [dehom_F] using IsLocalization.Away.mul_invSelf (S := La P) (dehom K t P)
  have := Localization.awayLift_mk ((algebraMap (MvPolynomial (Fin t) K) (La P)).comp
    (dehom K t).toRingHom) (X 0 * P) a (IsLocalization.Away.invSelf (dehom K t P)) hv n
  simpa [psi, val_mkR] using this


include hP in
lemma phi_algebraMap (q : MvPolynomial (Fin t) K) :
    phi hP (algebraMap (MvPolynomial (Fin t) K) (La P) q) = toR hP q :=
  IsLocalization.Away.lift_eq _ (isUnit_toR hP) q

include hP in
lemma psi_phi (x : La P) : psi P (phi hP x) = x := by
  have key : (psi P).comp ((phi hP).comp (algebraMap (MvPolynomial (Fin t) K) (La P))) =
      algebraMap (MvPolynomial (Fin t) K) (La P) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · show psi P (phi hP (algebraMap _ _ (C c))) = algebraMap _ _ (C c)
      have hc : cK P c = mkR hP 0 (C c)
          (by rw [zero_mul, mem_homogeneousSubmodule]; exact isHomogeneous_C _ c) := by
        apply HomogeneousLocalization.val_injective
        rw [val_cK, val_mkR, mk_eq_mul, pow_zero, mul_one, algebraMap_C_away]
      rw [phi_algebraMap hP, toR, eval₂Hom_C, hc, psi_mkR hP, pow_zero, mul_one]
      simp
    · show psi P (phi hP (algebraMap _ _ (X j))) = algebraMap _ _ (X j)
      rw [phi_algebraMap hP, toR, eval₂Hom_X', psi_mkR hP, pow_one]
      simp only [map_mul, dehom_X_succ]
      linear_combination (algebraMap (MvPolynomial (Fin t) K) (La P) (X j)) *
        IsLocalization.Away.mul_invSelf (S := La P) (dehom K t P)
  have this : (psi P).comp (phi hP) = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers (dehom K t P))
      (by rw [RingHom.comp_assoc, key]; rfl)
  exact DFunLike.congr_fun this x

include hP in
lemma phi_surjective : Function.Surjective (phi hP) := by
  intro y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (F_mem hP) y
  have ha' : a ∈ homogeneousSubmodule (Fin (t + 1)) K (n * (r + 1)) := by simpa using ha
  refine ⟨algebraMap (MvPolynomial (Fin t) K) (La P) (dehom K t a) *
    IsLocalization.Away.invSelf (dehom K t P) ^ n, ?_⟩
  show _ = mkR hP n a ha'
  have hv : (toR hP (dehom K t P)).val *
      (phi hP (IsLocalization.Away.invSelf (dehom K t P))).val = 1 := by
    have h := congrArg (fun z => (phi hP z).val)
      (IsLocalization.Away.mul_invSelf (S := La P) (dehom K t P))
    simp only [map_mul, map_one, phi_algebraMap hP, val_one, val_mul] at h
    exact h
  rw [val_toR_dehom hP] at hv
  set vw := (phi hP (IsLocalization.Away.invSelf (dehom K t P))).val with hvw
  have h1 := algebraMap_X0_mul_u (P := P)
  have h2 := algebraMap_F_mul_invSelf (P := P)
  have key : u P ^ (r + 1) * vw = IsLocalization.Away.invSelf (X 0 * P) := by
    linear_combination (-(u P ^ (r + 1) * vw)) * h2 +
      (IsLocalization.Away.invSelf (X 0 * P) * (u P ^ r *
        algebraMap (MvPolynomial (Fin (t + 1)) K) (Lc P) P * vw)) * h1 +
      IsLocalization.Away.invSelf (X 0 * P) * hv
  apply HomogeneousLocalization.val_injective
  rw [map_mul, map_pow, phi_algebraMap hP, val_mul, val_pow, val_toR, ← AlgHom.comp_apply,
    ← fracHom_eq_comp, fracHom_eq_of_mem (n * (r + 1)) a ha', val_mkR, mk_eq_mul, ← key]
  ring


include hP in
/-- The dehomogenisation isomorphism `K[x][1/dehom P] ≃+* K[X]_{(X₀ P)}`. -/
noncomputable def projChartEquiv : La P ≃+* Rc P :=
  RingEquiv.ofBijective (phi hP)
    ⟨Function.LeftInverse.injective (psi_phi hP), phi_surjective hP⟩

include hP in
lemma projChartEquiv_algebraMap (c : K) :
    projChartEquiv hP (algebraMap K (La P) c) =
      fromZeroRingHom (homogeneousSubmodule (Fin (t + 1)) K) _
        (algebraMap K (homogeneousSubmodule (Fin (t + 1)) K 0) c) := by
  have : algebraMap K (La P) c = algebraMap (MvPolynomial (Fin t) K) (La P) (C c) := by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin t) K) _ c, algebraMap_eq]
  rw [this]
  show phi hP _ = _
  rw [phi_algebraMap hP, toR, eval₂Hom_C]
  rfl

open AlgebraicGeometry CategoryTheory in
include hP in
/-- **Affine chart of a principal open of `ℙ^t`.**  For `P` homogeneous of degree `r`,
`D₊(X₀ P) ≅ Spec K[x₁,…,x_t][1/dehom P]` over `K`. -/
theorem exists_iso_basicOpen {F : MvPolynomial (Fin (t + 1)) K} (hFeq : F = X 0 * P) :
    ∃ e : (Proj.basicOpen (homogeneousSubmodule (Fin (t + 1)) K) F).toScheme ≅
        Spec (.of (Localization.Away (dehom K t P))),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away (dehom K t P)))) =
        (Proj.basicOpen (homogeneousSubmodule (Fin (t + 1)) K) F).ι ≫
          Proj.toSpecZero (homogeneousSubmodule (Fin (t + 1)) K) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap K (homogeneousSubmodule (Fin (t + 1)) K 0))) := by
  subst hFeq
  let e₁ := Proj.basicOpenIsoSpec (homogeneousSubmodule (Fin (t + 1)) K) (X 0 * P)
    (F_mem hP) (Nat.succ_pos r)
  refine ⟨e₁ ≪≫ Scheme.Spec.mapIso (projChartEquiv hP).toCommRingCatIso.op, ?_⟩
  have h0 := Proj.awayι_toSpecZero (homogeneousSubmodule (Fin (t + 1)) K) (X 0 * P)
    (F_mem hP) (Nat.succ_pos r)
  have h1 : e₁.hom ≫ Proj.awayι (homogeneousSubmodule (Fin (t + 1)) K) (X 0 * P)
      (F_mem hP) (Nat.succ_pos r) = (Proj.basicOpen (homogeneousSubmodule (Fin (t + 1)) K)
        (X 0 * P)).ι := by
    rw [← Proj.basicOpenIsoSpec_inv_ι]; simp [e₁]
  have hring : CommRingCat.ofHom (algebraMap K (Localization.Away (dehom K t P))) ≫
      (projChartEquiv hP).toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap K (homogeneousSubmodule (Fin (t + 1)) K 0)) ≫
        CommRingCat.ofHom (fromZeroRingHom (homogeneousSubmodule (Fin (t + 1)) K) _) := by
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    exact projChartEquiv_algebraMap hP c
  have h2 : Proj.awayι (homogeneousSubmodule (Fin (t + 1)) K) (X 0 * P) (F_mem hP)
      (Nat.succ_pos r) ≫ Proj.toSpecZero (homogeneousSubmodule (Fin (t + 1)) K) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (homogeneousSubmodule (Fin (t + 1)) K 0))) =
      Spec.map (CommRingCat.ofHom (fromZeroRingHom (homogeneousSubmodule (Fin (t + 1)) K) _)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (homogeneousSubmodule (Fin (t + 1)) K 0))) := by
    rw [← Category.assoc, h0]
  rw [← h1, Category.assoc, h2]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Category.assoc]
  congr 1
  change Spec.map (projChartEquiv hP).toCommRingCatIso.hom ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map hring

end

end ChowlaDraft.ProjChart
