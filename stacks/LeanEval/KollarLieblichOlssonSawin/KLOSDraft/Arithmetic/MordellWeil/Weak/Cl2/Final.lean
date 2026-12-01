module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Cl2.Kept

set_option maxSynthPendingDepth 3

/-!
# `Gsq R / Usq R` is finite for a number field

The map `a ↦ [∏_{v kept} v^{ord_v(a)/2}] ∈ Cl(𝓞 K)` is a homomorphism `Gsq R → Cl(𝓞 K)` whose
kernel lies in `Usq R`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.Cl2

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open KLOS.MordellWeil.Weak
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] (R : Subalgebra ℤ K) [IsIntegrallyClosed R]
  [IsFractionRing R K]

open Classical in
/-- Half the order at kept primes (and `0` at the others). -/
def halfFun (a : ↥(Gsq R)) (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  if Kept R v then ord v ((a : Kˣ) : K) / 2 else 0

theorem halfFun_finite (a : ↥(Gsq R)) : (Function.support (halfFun R a)).Finite := by
  have h := FractionalIdeal.finite_factors (R := 𝓞 K) (K := K)
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ ((a : Kˣ) : K))
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun v hv => ?_
  intro h0
  apply hv
  have : ord v ((a : Kˣ) : K) = 0 := h0
  simp [halfFun, this]

/-- Half the divisor of `a ∈ Gsq R`, supported on kept primes. -/
def half : ↥(Gsq R) →* Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ) where
  toFun a := Multiplicative.ofAdd (Finsupp.ofSupportFinite (halfFun R a) (halfFun_finite R a))
  map_one' := by
    ext v
    show halfFun R 1 v = 0
    unfold halfFun
    split_ifs <;> simp [ord, FractionalIdeal.count_one]
  map_mul' a b := by
    ext v
    simp only [Finsupp.ofSupportFinite_coe, toAdd_mul, toAdd_ofAdd, Finsupp.coe_add,
      Pi.add_apply, halfFun]
    split_ifs with hk
    · have ha := ord_dvd_two_of_mem_Gsq a.2 hk
      have hmul : ord v (((a * b : ↥(Gsq R)) : Kˣ) : K) = ord v ((a : Kˣ) : K) +
          ord v ((b : Kˣ) : K) := by
        simp only [Subgroup.coe_mul, Units.val_mul]
        exact ord_mul v (a : Kˣ).ne_zero (b : Kˣ).ne_zero
      rw [hmul, Int.add_ediv_of_dvd_left ha]
    · simp

variable {R}

/-- The prime `v` as a unit fractional ideal. -/
def idealUnit (v : HeightOneSpectrum (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)

variable (K) in
/-- `e ↦ ∏ v^{e v}`. -/
def divisorIdeal : Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ) →* (FractionalIdeal (𝓞 K)⁰ K)ˣ
    where
  toFun e := (Multiplicative.toAdd e).prod fun v n => idealUnit v ^ n
  map_one' := by simp
  map_mul' e e' := by
    simp only [toAdd_mul]
    rw [Finsupp.prod_add_index']
    · intro v; simp
    · intro v n m; simp [zpow_add]

theorem coe_divisorIdeal (e : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    ((divisorIdeal K (Multiplicative.ofAdd e) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) =
    e.prod fun v n => (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ n := by
  show ((e.prod fun v n => idealUnit v ^ n : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = _
  rw [Finsupp.prod, Finsupp.prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  rfl

/-- The class map. -/
def clMap : ↥(Gsq R) →* ClassGroup (𝓞 K) :=
  (ClassGroup.mk K).comp ((divisorIdeal K).comp (half R))

theorem exists_gen_of_clMap_eq_one {a : ↥(Gsq R)} (h : clMap a = 1) :
    ∃ c : K, c ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 K), Kept R v →
      ord v c = ord v ((a : Kˣ) : K) / 2 := by
  have h' : ClassGroup.mk K (divisorIdeal K (half R a)) = 1 := h
  have hp := (ClassGroup.mk_eq_one_iff).1 h'
  obtain ⟨c, hc⟩ := (FractionalIdeal.isPrincipal_iff _).1 hp
  set e : HeightOneSpectrum (𝓞 K) →₀ ℤ := Multiplicative.toAdd (half R a) with he
  have hI : ((divisorIdeal K (half R a) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = e.prod fun v n => (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ n :=
    coe_divisorIdeal e
  have hne : (FractionalIdeal.spanSingleton (𝓞 K)⁰ c) ≠ 0 := by
    rw [← hc]; exact Units.ne_zero _
  refine ⟨c, FractionalIdeal.spanSingleton_ne_zero_iff.1 hne, fun v hv => ?_⟩
  have h1 : ord v c = e v := by
    unfold ord
    rw [← hc, hI]
    exact FractionalIdeal.count_finsuppProd K v e
  rw [h1]
  classical
  show halfFun R a v = _
  simp [halfFun, hv]

theorem exists_unit_of_ord_eq_zero {x : K} (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), Kept R v → ord v x = 0) :
    ∃ u : Rˣ, ((u : R) : K) = x := by
  have h1 : ∀ y : K, y ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 K), Kept R v → ord v y = 0) → y ∈ R := by
    intro y hy hv
    refine mem_of_val_le_one fun v hk => ?_
    rw [valuation_eq_exp_neg_ord v hy, hv v hk]
    simp
  have hxR : x ∈ R := h1 x hx h
  have hxiR : x⁻¹ ∈ R := h1 x⁻¹ (inv_ne_zero hx) fun v hk => by rw [ord_inv, h v hk]; simp
  refine ⟨⟨⟨x, hxR⟩, ⟨x⁻¹, hxiR⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (mul_inv_cancel₀ hx)
  · exact Subtype.ext (inv_mul_cancel₀ hx)

theorem ker_clMap_le_Usq {a : ↥(Gsq R)} (h : clMap a = 1) : ((a : Kˣ)) ∈ Usq R := by
  obtain ⟨c, hc0, hc⟩ := exists_gen_of_clMap_eq_one h
  have hx0 : ((a : Kˣ) : K) * (c ^ 2)⁻¹ ≠ 0 := mul_ne_zero (a : Kˣ).ne_zero
    (inv_ne_zero (pow_ne_zero 2 hc0))
  obtain ⟨u, hu⟩ := exists_unit_of_ord_eq_zero (R := R) hx0 fun v hk => by
    rw [ord_mul v (a : Kˣ).ne_zero (inv_ne_zero (pow_ne_zero 2 hc0)), ord_inv,
      ord_pow v hc0, hc v hk]
    obtain ⟨m, hm⟩ := ord_dvd_two_of_mem_Gsq a.2 hk
    rw [hm]
    omega
  have : (a : Kˣ) = Units.map (R.val.toMonoidHom : R →* K) u * (Units.mk0 c hc0) ^ 2 := by
    ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, Units.val_mk0]
    show _ = ((u : R) : K) * c ^ 2
    rw [hu]
    field_simp
  rw [this]
  exact Subgroup.mul_mem_sup ⟨u, rfl⟩ ⟨Units.mk0 c hc0, rfl⟩

/-- `Gsq R / Usq R` is finite (for `R` an integrally closed overring of `𝓞 K`). -/
theorem finite_Gsq_div_Usq_of_integrallyClosed :
    Finite (↥(Gsq R) ⧸ (Usq R).subgroupOf (Gsq R)) := by
  haveI : Finite (ClassGroup (𝓞 K)) := inferInstance
  haveI : Finite (clMap (R := R)).range := inferInstance
  have hker : (clMap (R := R)).ker ≤ (Usq R).subgroupOf (Gsq R) := fun a ha =>
    ker_clMap_le_Usq ((MonoidHom.mem_ker).1 ha)
  have : ((Usq R).subgroupOf (Gsq R)).FiniteIndex := Subgroup.finiteIndex_of_le hker
  exact Subgroup.finiteIndex_iff_finite_quotient.1 this

end KLOS.MordellWeil.Weak.Cl2

end
