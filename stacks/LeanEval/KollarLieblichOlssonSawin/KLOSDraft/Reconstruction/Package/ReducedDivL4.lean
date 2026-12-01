module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneVal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODBasic
public import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

set_option maxSynthPendingDepth 3

/-!
# L4: `Γ(U)/(a)` is reduced iff `a` is squarefree at the codimension-one points of `U`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

section Alg

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]

/-- If `A/(a)` is reduced, then the localization has no nonzero elements squaring into `(a)`
that are not in `(a)`. -/
theorem mem_span_of_sq_mem_span (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime R P] (a : A) (hred : IsReduced (A ⧸ Ideal.span {a})) (y : R)
    (hy : y ^ 2 ∈ Ideal.span {algebraMap A R a}) : y ∈ Ideal.span {algebraMap A R a} := by
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.primeCompl P) y
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.primeCompl P) w
  dsimp only at hy hw
  have hS := IsLocalization.mk'_spec R x s
  have hT := IsLocalization.mk'_spec R c t
  have h1 : algebraMap A R (x ^ 2 * t) = algebraMap A R (a * c * s ^ 2) := by
    simp only [map_mul, map_pow]
    linear_combination (algebraMap A R a * algebraMap A R s ^ 2) * hT -
      (algebraMap A R s ^ 2 * algebraMap A R t) * hw -
      ((IsLocalization.mk' R x s) * algebraMap A R s + algebraMap A R x) * algebraMap A R t * hS
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists (Ideal.primeCompl P) R).1 h1
  have hz2 : (u * x * t : A) ^ 2 ∈ Ideal.span {a} :=
    Ideal.mem_span_singleton'.2 ⟨u * t * u * c * s ^ 2, by linear_combination (-(u * t : A)) * hu⟩
  have hz : (u * x * t : A) ∈ Ideal.span {a} := by
    have h0 : Ideal.Quotient.mk (Ideal.span {a}) (u * x * t) = 0 :=
      IsReduced.eq_zero _ ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hz2⟩
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hz
  have hU : IsUnit (algebraMap A R (u : A)) := IsLocalization.map_units R u
  have hSu : IsUnit (algebraMap A R s) := IsLocalization.map_units R s
  have hTu : IsUnit (algebraMap A R t) := IsLocalization.map_units R t
  have hV : IsUnit (algebraMap A R (u : A) * algebraMap A R s * algebraMap A R t) :=
    (hU.mul hSu).mul hTu
  obtain ⟨v, hv⟩ := hV
  have key : IsLocalization.mk' R x s * (algebraMap A R (u : A) * algebraMap A R s *
      algebraMap A R t) = algebraMap A R e * algebraMap A R a := by
    have := congrArg (algebraMap A R) he
    simp only [map_mul] at this
    linear_combination (algebraMap A R (u : A) * algebraMap A R t) * hS - this
  refine Ideal.mem_span_singleton'.2 ⟨algebraMap A R e * ↑v⁻¹, ?_⟩
  have h2 : IsLocalization.mk' R x s * (v : R) = algebraMap A R e * algebraMap A R a := by
    rw [hv]; exact key
  calc algebraMap A R e * ↑v⁻¹ * algebraMap A R a
      = (algebraMap A R e * algebraMap A R a) * ↑v⁻¹ := by ring
    _ = (IsLocalization.mk' R x s * (v : R)) * ↑v⁻¹ := by rw [h2]
    _ = IsLocalization.mk' R x s := by simp

end Alg

section DVR

theorem dvr_witness {R : Type*} [CommRing R] [IsDomain R] {ϖ r : R} (hϖ : Irreducible ϖ) {m : ℕ}
    (u : Rˣ) (hr : r = u * ϖ ^ m) (hm : 2 ≤ m) :
    (ϖ ^ (m - 1)) ^ 2 ∈ Ideal.span {r} ∧ ϖ ^ (m - 1) ∉ Ideal.span {r} := by
  have hdvd : ∀ k : ℕ, r ∣ ϖ ^ k ↔ ϖ ^ m ∣ ϖ ^ k := fun k => by
    rw [hr]; exact Units.mul_left_dvd
  refine ⟨?_, ?_⟩
  · rw [Ideal.mem_span_singleton, ← pow_mul, hdvd, pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit]
    omega
  · rw [Ideal.mem_span_singleton, hdvd, pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit]
    omega

end DVR

section Scheme

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem ord_pow_L4 {f : X.functionField} (hf : f ≠ 0) (k : ℕ) (x : X) :
    X.ord (f ^ k) x = k * X.ord f x := by
  induction k with
  | zero => simpa using ord_one x
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero n hf) hf, ih]
    push_cast; ring

theorem ord_germ_nonneg_L4 {U : X.Opens} [Nonempty U] (b : Γ(X, U)) {y : X} (hy : Order.coheight y = 1)
    (hyU : y ∈ U) : 0 ≤ X.ord (X.germToFunctionField U b) y := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hyU b]
  exact ord_nonneg_of_mem_loc hy (algebraMap_mem_loc y _)

end Scheme

section Main

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem reduced_quotient_iff_of_normal {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    {a : Γ(X, U)} (ha : a ≠ 0) :
    _root_.IsReduced (Γ(X, U) ⧸ Ideal.span {a}) ↔
      ∀ Z : CodimOne X, Z.1 ∈ U → X.ord (X.germToFunctionField U a) Z.1 ≤ 1 := by
  have ha0 : X.germToFunctionField U a ≠ 0 := fun h =>
    ha ((X.germToFunctionField_injective U) (by rw [h, map_zero]))
  constructor
  · intro hred Z hZ
    by_contra hlt
    push Not at hlt
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨Z.1, hZ⟩ : U)
    haveI := hU.isLocalization_stalk (⟨Z.1, hZ⟩ : U)
    haveI := isDiscreteValuationRing_stalk_of_coheight_eq_one (X := X) Z.2
    have hι : ∀ b : Γ(X, U), algebraMap (X.presheaf.stalk Z.1) X.functionField
        (algebraMap Γ(X, U) (X.presheaf.stalk Z.1) b) = X.germToFunctionField U b := fun b =>
      Scheme.algebraMap_germ_eq_germToFunctionField X hZ b
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk Z.1)
    have hr0 : algebraMap Γ(X, U) (X.presheaf.stalk Z.1) a ≠ 0 := fun h => ha0 (by
      rw [← hι, h, map_zero])
    obtain ⟨m, u, hru⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
    have hinj := IsFractionRing.injective (X.presheaf.stalk Z.1) X.functionField
    have hϖ0 : algebraMap (X.presheaf.stalk Z.1) X.functionField ϖ ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
    have hu0 : algebraMap (X.presheaf.stalk Z.1) X.functionField (u : X.presheaf.stalk Z.1) ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 u.ne_zero
    have hordϖ : X.ord (algebraMap (X.presheaf.stalk Z.1) X.functionField ϖ) Z.1 = 1 := by
      rw [ord_algebraMap Z.2 hϖ.ne_zero, Ring.ord_of_irreducible hϖ]; rfl
    have hordu : X.ord (algebraMap (X.presheaf.stalk Z.1) X.functionField (u : X.presheaf.stalk Z.1))
        Z.1 = 0 := ord_eq_zero_of_isUnitAt ((isUnitAt_algebraMap_iff u.ne_zero).2 u.isUnit)
    have hordr : X.ord (X.germToFunctionField U a) Z.1 = m := by
      rw [← hι, hru, map_mul, map_pow, Scheme.ord_mul hu0 (pow_ne_zero m hϖ0), hordu,
        ord_pow_L4 hϖ0, hordϖ]
      simp
    have hm : 2 ≤ m := by omega
    obtain ⟨h1, h2⟩ := dvr_witness hϖ u hru hm
    exact h2 (mem_span_of_sq_mem_span (hU.primeIdealOf (⟨Z.1, hZ⟩ : U)).asIdeal a hred _ h1)
  · intro H
    refine ⟨fun x hx => ?_⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨k, hk⟩ := hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hk
    obtain ⟨b, hb⟩ := hk
    rw [Ideal.Quotient.eq_zero_iff_mem]
    by_cases hz : z = 0
    · simp [hz]
    have hg : ∀ w : Γ(X, U), w ≠ 0 → X.germToFunctionField U w ≠ 0 := fun w hw h =>
      hw ((X.germToFunctionField_injective U) (by rw [h, map_zero]))
    have hz0 := hg z hz
    have hb0 : b ≠ 0 := fun h => hz (pow_eq_zero_iff'.1 (by rw [← hb, h, zero_mul]) |>.1)
    have hbz := congrArg (X.germToFunctionField U) hb
    rw [map_mul, map_pow] at hbz
    have hf0 : X.germToFunctionField U z / X.germToFunctionField U a ≠ 0 := div_ne_zero hz0 ha0
    obtain ⟨c, hc⟩ := Scheme.exists_germ_eq_of_forall_zero_le_ord U hf0 fun y hy hyU => by
      have hya := H ⟨y, hy⟩ hyU
      have ha1 := ord_germ_nonneg_L4 a hy hyU
      have hb1 := ord_germ_nonneg_L4 b hy hyU
      have hz1 := ord_germ_nonneg_L4 z hy hyU
      have hrel : (k : ℤ) * X.ord (X.germToFunctionField U z) y =
          X.ord (X.germToFunctionField U b) y + X.ord (X.germToFunctionField U a) y := by
        rw [← ord_pow_L4 hz0, ← Scheme.ord_mul (hg b hb0) ha0, hbz]
      rw [div_eq_mul_inv, Scheme.ord_mul hz0 (inv_ne_zero ha0), ord_inv ha0]
      simp only at hya
      rcases eq_or_lt_of_le hz1 with h0 | hpos
      · rw [← h0] at hrel
        omega
      · omega
    refine Ideal.mem_span_singleton'.2 ⟨c, (X.germToFunctionField_injective U) ?_⟩
    rw [map_mul, hc, div_mul_cancel₀ _ ha0]

end Main

end KLOS

end
