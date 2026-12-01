module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# A finite-type algebra map to the fraction field factors through a principal localization
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Descent.E123

theorem exists_away_lift (R K B : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    (φ : B →ₐ[R] K) :
    ∃ (a : R) (ha : a ≠ 0) (ψ : B →ₐ[R] Localization.Away a),
      (Localization.mapToFractionRing K (Submonoid.powers a) (Localization.Away a)
        (powers_le_nonZeroDivisors_of_noZeroDivisors ha)).comp ψ = φ := by
  classical
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType R B)
  have hfrac : ∀ i : Fin n, ∃ c s : R, s ≠ 0 ∧ φ (f (MvPolynomial.X i)) =
      algebraMap R K c * (algebraMap R K s)⁻¹ := by
    intro i
    obtain ⟨c, s, hs, h⟩ := IsFractionRing.div_surjective (A := R) (φ (f (MvPolynomial.X i)))
    exact ⟨c, s, nonZeroDivisors.ne_zero hs, by rw [← h, div_eq_mul_inv]⟩
  choose c s hs hcs using hfrac
  set a : R := ∏ i, s i with ha_def
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hs i
  refine ⟨a, ha, ?_⟩
  set m := Localization.mapToFractionRing K (Submonoid.powers a) (Localization.Away a)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha) with hm
  have hS := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have hinj : Function.Injective m := by
    rw [hm, Localization.mapToFractionRing]
    refine (IsLocalization.lift_injective_iff _).2 (fun x y => ⟨fun h => ?_, fun h => ?_⟩)
    · exact congr_arg _ (IsLocalization.injective _ hS h)
    · exact congr_arg _ (IsFractionRing.injective R K h)
  have hrange : ∀ i, φ (f (MvPolynomial.X i)) ∈ m.range := by
    intro i
    rw [hm, Localization.subalgebra.mem_range_mapToFractionRing_iff_ofField]
    have hdvd : s i ∣ a := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨c i * r, a, Submonoid.mem_powers a, ?_⟩
    rw [hcs i]
    have hsK : algebraMap R K (s i) ≠ 0 := by
      simpa using (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (hs i)
    have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ ha)
    have hrK : algebraMap R K r ≠ 0 := by
      simpa using (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hr0
    rw [hr, map_mul, map_mul]
    field_simp
  choose t ht using hrange
  let ρ : MvPolynomial (Fin n) R →ₐ[R] Localization.Away a := MvPolynomial.aeval t
  have hρ : m.comp ρ = φ.comp f := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simpa [ρ] using ht i
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker ρ.toRingHom := by
    intro g hg
    have h1 : φ (f g) = 0 := by
      have : f g = 0 := hg
      simp [this]
    have h2 : m (ρ g) = 0 := by
      have := congrArg (fun F => F g) hρ
      simpa [h1] using this
    exact hinj (by simpa using h2)
  refine ⟨AlgHom.liftOfSurjective f hf ρ hker, ?_⟩
  ext b
  obtain ⟨x, rfl⟩ := hf b
  have := congrArg (fun F => F x) hρ
  simpa using this

end KLOS.Descent.E123

end
