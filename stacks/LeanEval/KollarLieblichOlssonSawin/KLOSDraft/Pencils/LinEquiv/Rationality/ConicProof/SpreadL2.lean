module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Spreading out rational functions over a finitely generated base

Level 2 of the spreading-out argument in the conic rationality proof. A finite family of
rational functions `x : σ → RatFunc E` is spread out over a finitely generated `k`-subalgebra
`B ⊆ E`: there is `D ≠ 0` in `B` such that for every specialisation `ρ : B → K` with `ρ D ≠ 0`
there are rational functions `x'` over `K` satisfying all the polynomial relations of `x` over
`k` and non-constant exactly where `x` is. Uses a nonvanishing minor argument
(`exists_minor`, `exists_minor_lift`) and the localisation `B[X]_{Q̃}` with specialisation `psi`.

## Main results
* `KLOS.Conic.SpreadL2.exists_minor` : two non-proportional polynomials have a nonvanishing `2×2` coefficient minor.
* `KLOS.Conic.SpreadL2.exists_minor_lift` : spreading out non-proportionality over `B`.
* `KLOS.Conic.SpreadL2.polyToRat`, `psi`, `xB` : specialisation maps and the generic fraction in the localisation.
* `KLOS.Conic.SpreadL2.exists_lift` : a polynomial with coefficients in `k[C]` lifts to `(k[C])[X]`.
* `KLOS.Conic.spread_proof` : the spreading-out statement above.
-/

@[expose] public noncomputable section

universe u v w

open Polynomial

namespace KLOS.Conic.SpreadL2

theorem exists_minor {E : Type*} [Field E] (P Q : E[X]) (hQ : Q ≠ 0) (h : ∀ c, P ≠ C c * Q) :
    ∃ n m, P.coeff n * Q.coeff m - P.coeff m * Q.coeff n ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, Q.coeff m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ (Polynomial.ext fun n => by simpa using hcon n)
  have hne : P - C (P.coeff m / Q.coeff m) * Q ≠ 0 := fun h0 =>
    h _ (sub_eq_zero.mp h0)
  obtain ⟨n, hn⟩ : ∃ n, (P - C (P.coeff m / Q.coeff m) * Q).coeff n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Polynomial.ext fun n => by simpa using hcon n)
  refine ⟨n, m, ?_⟩
  rw [coeff_sub, coeff_C_mul] at hn
  intro h0
  apply hn
  field_simp
  linear_combination h0

theorem exists_minor_lift {k : Type u} [Field k] {E : Type w} [Field E] [Algebra k E]
    (B : Subalgebra k E) (P Q : B[X]) (hQ : Q.map (algebraMap B E) ≠ 0)
    (h : ∀ c : E, P.map (algebraMap B E) ≠ C c * Q.map (algebraMap B E)) :
    ∃ m : B, m ≠ 0 ∧ ∀ (K : Type u) [Field K] [Algebra k K] (ρ : B →ₐ[k] K), ρ m ≠ 0 →
      ∀ c : K, P.map (ρ : B →+* K) ≠ C c * Q.map (ρ : B →+* K) := by
  obtain ⟨n, m, hnm⟩ := exists_minor _ _ hQ h
  refine ⟨P.coeff n * Q.coeff m - P.coeff m * Q.coeff n, ?_, ?_⟩
  · intro h0
    apply hnm
    simp only [coeff_map]
    have := congrArg (algebraMap B E) h0
    simpa using this
  · intro K _ _ ρ hρ c hc
    apply hρ
    have h1 := congrArg (fun p => p.coeff n) hc
    have h2 := congrArg (fun p => p.coeff m) hc
    simp only [coeff_map, coeff_C_mul] at h1 h2
    simp only [map_sub, map_mul]
    change ρ (P.coeff n) * ρ (Q.coeff m) - ρ (P.coeff m) * ρ (Q.coeff n) = 0
    change ρ (P.coeff n) = c * ρ (Q.coeff n) at h1
    change ρ (P.coeff m) = c * ρ (Q.coeff m) at h2
    rw [h1, h2]; ring

section Local

variable {k : Type u} [Field k] {B : Type*} [CommRing B] [Algebra k B]
  {F : Type*} [Field F] [Algebra k F]

/-- `B[X] → F[X] → RatFunc F`. -/
def polyToRat (φ : B →ₐ[k] F) : B[X] →ₐ[k] RatFunc F :=
  (IsScalarTower.toAlgHom k F[X] (RatFunc F)).comp (Polynomial.mapAlgHom φ)

theorem polyToRat_apply (φ : B →ₐ[k] F) (p : B[X]) :
    polyToRat φ p = algebraMap F[X] (RatFunc F) (p.map (φ : B →+* F)) := rfl

theorem polyToRat_ne_zero (φ : B →ₐ[k] F) {p : B[X]} (h : p.map (φ : B →+* F) ≠ 0) :
    polyToRat φ p ≠ 0 := by
  rw [polyToRat_apply]
  exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 h

/-- The induced map on the localisation at `Qt`. -/
def psi (φ : B →ₐ[k] F) (Qt : B[X]) (h : Qt.map (φ : B →+* F) ≠ 0) :
    Localization.Away Qt →ₐ[k] RatFunc F :=
  IsLocalization.liftAlgHom (M := Submonoid.powers Qt) (f := polyToRat φ) (by
    rintro ⟨y, n, rfl⟩
    refine IsUnit.mk0 _ (polyToRat_ne_zero φ ?_)
    simp only [Polynomial.map_pow]
    exact pow_ne_zero _ h)

theorem psi_algebraMap (φ : B →ₐ[k] F) (Qt : B[X]) (h : Qt.map (φ : B →+* F) ≠ 0) (p : B[X]) :
    psi φ Qt h (algebraMap B[X] (Localization.Away Qt) p) = polyToRat φ p := by
  simp [psi]

theorem psi_injective [IsDomain B] (φ : B →ₐ[k] F) (hφ : Function.Injective φ) (Qt : B[X])
    (hQt : Qt ≠ 0) (h : Qt.map (φ : B →+* F) ≠ 0) : Function.Injective (psi φ Qt h) := by
  have hinj : Function.Injective (polyToRat φ) := by
    intro p q hpq
    rw [polyToRat_apply, polyToRat_apply] at hpq
    exact Polynomial.map_injective _ hφ ((RatFunc.algebraMap_injective F) hpq)
  have : Function.Injective (IsLocalization.lift (M := Submonoid.powers Qt)
      (S := Localization.Away Qt) (g := (polyToRat φ : B[X] →+* RatFunc F)) (by
    rintro ⟨y, n, rfl⟩
    refine IsUnit.mk0 _ (polyToRat_ne_zero φ ?_)
    simp only [Polynomial.map_pow]
    exact pow_ne_zero _ h)) := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    constructor
    · intro hxy
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers Qt) _).1 hxy
      have hc0 : (c : B[X]) ≠ 0 := by
        obtain ⟨c, n, rfl⟩ := c
        exact pow_ne_zero _ hQt
      have := mul_left_cancel₀ hc0 hc
      rw [this]
    · intro hxy
      exact congrArg _ (hinj hxy)
  exact this

theorem isUnit_of_dvd (Qt Q : B[X]) (hdvd : Q ∣ Qt) :
    IsUnit (algebraMap B[X] (Localization.Away Qt) Q) :=
  isUnit_of_dvd_unit (map_dvd _ hdvd) (IsLocalization.Away.algebraMap_isUnit Qt)

/-- `P / Q` in the localisation at a multiple `Qt` of `Q`. -/
def xB (Qt P Q : B[X]) (hdvd : Q ∣ Qt) : Localization.Away Qt :=
  algebraMap B[X] _ P * ((isUnit_of_dvd Qt Q hdvd).unit⁻¹ : (Localization.Away Qt)ˣ)

theorem xB_mul (Qt P Q : B[X]) (hdvd : Q ∣ Qt) :
    xB Qt P Q hdvd * algebraMap B[X] _ Q = algebraMap B[X] _ P := by
  unfold xB
  rw [mul_assoc]
  have := (isUnit_of_dvd Qt Q hdvd).unit.inv_mul
  rw [IsUnit.unit_spec] at this
  have h2 : (↑((isUnit_of_dvd Qt Q hdvd).unit⁻¹ : (Localization.Away Qt)ˣ) : Localization.Away Qt) *
      algebraMap B[X] _ Q = 1 := this
  rw [h2, mul_one]

theorem psi_xB (φ : B →ₐ[k] F) (Qt P Q : B[X]) (hdvd : Q ∣ Qt)
    (h : Qt.map (φ : B →+* F) ≠ 0) (hQ : Q.map (φ : B →+* F) ≠ 0) :
    psi φ Qt h (xB Qt P Q hdvd) = polyToRat φ P / polyToRat φ Q := by
  have h1 := congrArg (psi φ Qt h) (xB_mul Qt P Q hdvd)
  rw [map_mul, psi_algebraMap, psi_algebraMap] at h1
  exact eq_div_of_mul_eq (polyToRat_ne_zero φ hQ) h1

end Local

theorem exists_lift {k : Type u} [Field k] {E : Type w} [Field E] [Algebra k E] (C : Finset E)
    (p : E[X]) (hp : ∀ c ∈ p.coeffs, c ∈ Algebra.adjoin k (C : Set E)) :
    ∃ q : (Algebra.adjoin k (C : Set E))[X], q.map (algebraMap _ E) = p := by
  have : p ∈ Polynomial.lifts (algebraMap (Algebra.adjoin k (C : Set E)) E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases h0 : p.coeff n = 0
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨⟨_, hp _ (Polynomial.coeff_mem_coeffs h0)⟩, rfl⟩
  exact (Polynomial.mem_lifts _).1 this

end KLOS.Conic.SpreadL2

open KLOS.Conic.SpreadL2 in
theorem KLOS.Conic.spread_proof {k : Type u} [Field k] {E : Type w} [Field E] [Algebra k E] {σ : Type v}
    [Finite σ] (x : σ → RatFunc E) :
    ∃ (B : Subalgebra k E) (D : B), B.FG ∧ D ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (ρ : B →ₐ[k] K), ρ D ≠ 0 →
        ∃ x' : σ → RatFunc K,
          (∀ g : MvPolynomial σ k, MvPolynomial.aeval x g = 0 → MvPolynomial.aeval x' g = 0) ∧
          ∀ i, x i ∉ Set.range (algebraMap E (RatFunc E)) →
            x' i ∉ Set.range (algebraMap K (RatFunc K)) := by
  classical
  haveI := Fintype.ofFinite σ
  set P : σ → E[X] := fun i => (x i).num with hP
  set Q : σ → E[X] := fun i => (x i).denom with hQ
  have hQ0 : ∀ i, Q i ≠ 0 := fun i => RatFunc.denom_ne_zero (x i)
  have hxPQ : ∀ i, x i = algebraMap E[X] (RatFunc E) (P i) / algebraMap E[X] (RatFunc E) (Q i) :=
    fun i => (RatFunc.num_div_denom (x i)).symm
  let Cs : Finset E := Finset.univ.biUnion fun i => (P i).coeffs ∪ (Q i).coeffs
  let B : Subalgebra k E := Algebra.adjoin k (Cs : Set E)
  have hmem : ∀ (i : σ) (p : E[X]), (p = P i ∨ p = Q i) → ∀ c ∈ p.coeffs, c ∈ B := by
    intro i p hp c hc
    apply Algebra.subset_adjoin
    simp only [Cs, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    exact ⟨i, by rcases hp with rfl | rfl <;> simp [hc]⟩
  have hPl : ∀ i, ∃ q : B[X], q.map (algebraMap B E) = P i := fun i =>
    exists_lift Cs (P i) (hmem i _ (Or.inl rfl))
  have hQl : ∀ i, ∃ q : B[X], q.map (algebraMap B E) = Q i := fun i =>
    exists_lift Cs (Q i) (hmem i _ (Or.inr rfl))
  choose Pt hPt using hPl
  choose Qt hQt using hQl
  have hQt0 : ∀ i, (Qt i).map (algebraMap B E) ≠ 0 := fun i => by rw [hQt]; exact hQ0 i
  have hQtne : ∀ i, Qt i ≠ 0 := fun i h => hQt0 i (by rw [h]; simp)
  set Qp : B[X] := ∏ i, Qt i with hQp
  have hQpne : Qp ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hQtne i
  have hQpE : Qp.map (B.val : B →+* E) ≠ 0 := by
    rw [hQp, Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hQt0 i
  have hdvd : ∀ i, Qt i ∣ Qp := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hm : ∀ i, ∃ m : B, m ≠ 0 ∧ (x i ∉ Set.range (algebraMap E (RatFunc E)) →
      ∀ (K : Type u) [Field K] [Algebra k K] (ρ : B →ₐ[k] K), ρ m ≠ 0 →
        ∀ c : K, (Pt i).map (ρ : B →+* K) ≠ C c * (Qt i).map (ρ : B →+* K)) := by
    intro i
    by_cases hc : x i ∈ Set.range (algebraMap E (RatFunc E))
    · exact ⟨1, one_ne_zero, fun h => absurd hc h⟩
    · obtain ⟨m, hm0, hm⟩ := exists_minor_lift B (Pt i) (Qt i) (hQt0 i) (by
        intro c hcc
        apply hc
        refine ⟨c, ?_⟩
        rw [hxPQ i, ← hPt i, ← hQt i, hcc, map_mul]
        have : algebraMap E[X] (RatFunc E) ((Qt i).map (algebraMap B E)) ≠ 0 := by
          rw [hQt]
          exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective E)).2 (hQ0 i)
        rw [mul_div_assoc, div_self this, mul_one]
        exact (RatFunc.algebraMap_C c).symm)
      exact ⟨m, hm0, fun _ => hm⟩
  choose m hm0 hmρ using hm
  refine ⟨B, Qp.leadingCoeff * ∏ i, m i, ⟨Cs, rfl⟩,
    mul_ne_zero (leadingCoeff_ne_zero.2 hQpne)
      (Finset.prod_ne_zero_iff.2 fun i _ => hm0 i), ?_⟩
  intro K _ _ ρ hρ
  have hρ' : ρ Qp.leadingCoeff ≠ 0 ∧ ∀ i, ρ (m i) ≠ 0 := by
    rw [map_mul, map_prod] at hρ
    exact ⟨left_ne_zero_of_mul hρ, fun i =>
      Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hρ) i (Finset.mem_univ i)⟩
  have hQpK : Qp.map (ρ : B →+* K) ≠ 0 := by
    intro h0
    apply hρ'.1
    have := congrArg (fun p => p.coeff Qp.natDegree) h0
    simpa [coeff_map] using this
  have hQtK : ∀ i, (Qt i).map (ρ : B →+* K) ≠ 0 := by
    intro i h0
    apply hQpK
    rw [hQp, Polynomial.map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  refine ⟨fun i => psi ρ Qp hQpK (xB Qp (Pt i) (Qt i) (hdvd i)), ?_, ?_⟩
  · intro g hg
    have hxe : x = fun i => psi B.val Qp hQpE (xB Qp (Pt i) (Qt i) (hdvd i)) := by
      funext i
      rw [psi_xB _ _ _ _ _ _ (hQt0 i), hxPQ i, ← hPt i, ← hQt i]
      rfl
    rw [hxe, ← MvPolynomial.comp_aeval_apply] at hg
    have h0 : MvPolynomial.aeval (fun i => xB Qp (Pt i) (Qt i) (hdvd i)) g = 0 :=
      psi_injective B.val Subtype.val_injective Qp hQpne hQpE
      (by rw [hg, map_zero])
    rw [← MvPolynomial.comp_aeval_apply, h0, map_zero]
  · intro i hi ⟨c', hc'⟩
    have hx' := psi_xB ρ Qp (Pt i) (Qt i) (hdvd i) hQpK (hQtK i)
    simp only at hc'
    have e : algebraMap K (RatFunc K) c' = algebraMap K[X] (RatFunc K) (Polynomial.C c') :=
      (RatFunc.algebraMap_C c').symm
    rw [← hc', eq_div_iff (polyToRat_ne_zero ρ (hQtK i)), polyToRat_apply, polyToRat_apply,
      e, ← map_mul] at hx'
    exact hmρ i hi K ρ (hρ'.2 i) c' ((RatFunc.algebraMap_injective K) hx').symm

end
