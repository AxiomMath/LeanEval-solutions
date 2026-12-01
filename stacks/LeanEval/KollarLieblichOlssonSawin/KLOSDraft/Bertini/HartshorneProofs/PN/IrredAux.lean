module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Defs
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Order

set_option maxSynthPendingDepth 3

/-!
# Homogeneous components of power series and the ideal `q K[[X]]` for homogeneous `q`

For a homogeneous ideal `q ⊆ S = K[X₀,…,X_{N-1}]` we describe `q · K[[X]]` as the set of power
series all of whose homogeneous components lie in `q` (`Pset`), and show that for `q` prime this
ideal is prime (lowest-degree-term argument).
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Irred

variable {K : Type u} [Field K] {N : ℕ}

/-- Power series ring. -/
abbrev PS (K : Type u) [Field K] (N : ℕ) : Type u := MvPowerSeries (Fin N) K

/-- Coercion of polynomials to power series as a ring map. -/
abbrev ι (K : Type u) [Field K] (N : ℕ) : MvPolynomial (Fin N) K →+* PS K N :=
  MvPolynomial.coeToMvPowerSeries.ringHom

/-- The degree `d` homogeneous component of a power series, as a polynomial. -/
def comp (d : ℕ) (f : PS K N) : MvPolynomial (Fin N) K :=
  MvPolynomial.homogeneousComponent d (MvPowerSeries.truncTotal (d + 1) f)

theorem coe_comp (d : ℕ) (f : PS K N) :
    ι K N (comp d f) = MvPowerSeries.homogeneousComponent d f := by
  ext m
  simp only [comp, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_homogeneousComponent, MvPowerSeries.coeff_homogeneousComponent]
  by_cases h : Finsupp.degree m = d
  · simp [h, MvPowerSeries.coeff_truncTotal _ (show Finsupp.degree m < d + 1 by omega)]
  · simp [h]

theorem hc_mul (d : ℕ) (f g : PS K N) :
    MvPowerSeries.homogeneousComponent d (f * g) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d, MvPowerSeries.homogeneousComponent ij.1 f *
        MvPowerSeries.homogeneousComponent ij.2 g := by
  classical
  ext m
  rw [MvPowerSeries.coeff_homogeneousComponent, map_sum]
  simp_rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  by_cases hm : Finsupp.degree m = d
  · simp only [hm, if_true]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hd : Finsupp.degree ab.1 + Finsupp.degree ab.2 = d := by
      rw [← hm, ← hab, map_add]
    rw [Finset.sum_eq_single (Finsupp.degree ab.1, Finsupp.degree ab.2)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      simp only [ne_eq, Prod.mk.injEq] at hne
      by_cases h1 : i = Finsupp.degree ab.1
      · have : j ≠ Finsupp.degree ab.2 := fun h2 => hne ⟨h1, h2⟩
        simp [← h1, Ne.symm this]
      · simp [Ne.symm h1]
    · intro h; exact absurd (by simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hd) h
  · simp only [hm, if_false]
    refine (Finset.sum_eq_zero fun ab hab => ?_).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases h1 : Finsupp.degree ab.1 = ij.1
    · have : Finsupp.degree ab.2 ≠ ij.2 := by
        intro h2; apply hm; rw [← hab, map_add, h1, h2, hij]
      simp [h1, this]
    · simp [h1]

theorem ι_injective : Function.Injective (ι K N) := MvPolynomial.coe_injective _ _

theorem comp_add (d : ℕ) (f g : PS K N) : comp d (f + g) = comp d f + comp d g := by
  apply ι_injective
  rw [map_add, coe_comp, coe_comp, coe_comp, map_add]

theorem comp_zero (d : ℕ) : comp d (0 : PS K N) = 0 := by
  apply ι_injective
  rw [coe_comp, map_zero, map_zero]

theorem comp_mul (d : ℕ) (f g : PS K N) :
    comp d (f * g) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d, comp ij.1 f * comp ij.2 g := by
  apply ι_injective
  rw [coe_comp, hc_mul, map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [map_mul, coe_comp, coe_comp]

theorem comp_coe (d : ℕ) (p : MvPolynomial (Fin N) K) :
    comp d (ι K N p) = MvPolynomial.homogeneousComponent d p := by
  apply ι_injective
  rw [coe_comp]
  ext m
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_homogeneousComponent, MvPowerSeries.coeff_homogeneousComponent]

theorem comp_one_zero : comp 0 (1 : PS K N) = 1 := by
  apply ι_injective
  rw [coe_comp, (ι K N).map_one]
  ext m
  simp [MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_one,
    Finsupp.degree_eq_zero_iff]

/-- Power series all of whose homogeneous components lie in `q`. -/
def Pset (q : Ideal (MvPolynomial (Fin N) K)) : Ideal (PS K N) where
  carrier := {f | ∀ d, comp d f ∈ q}
  add_mem' {f g} hf hg d := by rw [comp_add]; exact q.add_mem (hf d) (hg d)
  zero_mem' d := by rw [comp_zero]; exact q.zero_mem
  smul_mem' c f hf d := by
    rw [smul_eq_mul, comp_mul]
    exact q.sum_mem fun ij _ => q.mul_mem_left _ (hf _)

theorem mem_Pset {q : Ideal (MvPolynomial (Fin N) K)} {f : PS K N} :
    f ∈ Pset q ↔ ∀ d, comp d f ∈ q := Iff.rfl

theorem map_le_Pset {q : Ideal (MvPolynomial (Fin N) K)} (hq : q.IsHomogeneous (grading K N)) :
    q.map (ι K N) ≤ Pset q := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp d
  show comp d (ι K N p) ∈ q
  rw [comp_coe]
  have h := hq d hp
  exact (MvPolynomial.decomposition.decompose'_apply p d) ▸ h

theorem isPrime_Pset (q : Ideal (MvPolynomial (Fin N) K)) [hp : q.IsPrime] :
    (Pset q : Ideal (PS K N)).IsPrime := by
  refine ⟨fun h => ?_, fun {f g} hfg => ?_⟩
  · rw [Ideal.eq_top_iff_one, mem_Pset] at h
    have := h 0
    rw [comp_one_zero] at this
    exact hp.ne_top ((Ideal.eq_top_iff_one q).2 this)
  · by_contra hcon
    push Not at hcon
    obtain ⟨hf, hg⟩ := hcon
    rw [mem_Pset] at hf hg hfg
    push Not at hf hg
    classical
    let d₀ := Nat.find hf
    let e₀ := Nat.find hg
    have hd₀ : comp d₀ f ∉ q := Nat.find_spec hf
    have he₀ : comp e₀ g ∉ q := Nat.find_spec hg
    have hd_lt : ∀ i < d₀, comp i f ∈ q := fun i hi => by
      have := Nat.find_min hf hi; simpa using this
    have he_lt : ∀ j < e₀, comp j g ∈ q := fun j hj => by
      have := Nat.find_min hg hj; simpa using this
    have hmem : (d₀, e₀) ∈ Finset.HasAntidiagonal.antidiagonal (d₀ + e₀) := by
      simp [Finset.HasAntidiagonal.mem_antidiagonal]
    have hsum := hfg (d₀ + e₀)
    rw [comp_mul, ← Finset.add_sum_erase _ _ hmem] at hsum
    have hrest : ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀),
        comp ij.1 f * comp ij.2 g ∈ q := by
      refine q.sum_mem fun ij hij => ?_
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hij
      obtain ⟨hne, hsm⟩ := hij
      by_cases h1 : ij.1 < d₀
      · exact q.mul_mem_right _ (hd_lt _ h1)
      · have h2 : ij.2 < e₀ := by
          by_contra h2
          apply hne
          have : ij.1 = d₀ := by omega
          have : ij.2 = e₀ := by omega
          exact Prod.ext ‹_› ‹_›
        exact q.mul_mem_left _ (he_lt _ h2)
    have : comp d₀ f * comp e₀ g ∈ q := by
      have := q.sub_mem hsum hrest
      simpa using this
    rcases hp.mem_or_mem this with h | h
    · exact hd₀ h
    · exact he₀ h

/-- Krull intersection: in a Noetherian ring, an ideal `J` is closed for the `𝔫`-adic topology when
`𝔫 ≤ jacobson ⊥`. -/
theorem mem_of_forall_mem_sup_pow {A : Type*} [CommRing A] [IsNoetherianRing A]
    (𝔫 J : Ideal A) (h𝔫 : 𝔫 ≤ Ideal.jacobson ⊥) (f : A) (hf : ∀ n : ℕ, f ∈ J ⊔ 𝔫 ^ n) :
    f ∈ J := by
  have hjac : 𝔫.map (Ideal.Quotient.mk J) ≤ Ideal.jacobson ⊥ := by
    have h1 : 𝔫 ≤ Ideal.jacobson J := h𝔫.trans (Ideal.jacobson_mono bot_le)
    have h2 := Ideal.map_jacobson_of_surjective (f := Ideal.Quotient.mk J)
      (Ideal.Quotient.mk_surjective (I := J)) (I := J) (by rw [Ideal.mk_ker])
    rw [Ideal.map_quotient_self] at h2
    exact (Ideal.map_mono h1).trans h2.le
  have := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := A ⧸ J) (𝔫.map (Ideal.Quotient.mk J)) hjac
  have hmem : Ideal.Quotient.mk J f ∈ (⨅ i : ℕ, (𝔫.map (Ideal.Quotient.mk J)) ^ i • (⊤ : Submodule (A ⧸ J) (A ⧸ J))) := by
    rw [Submodule.mem_iInf]
    intro n
    rw [smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]
    obtain ⟨j, hj, u, hu, rfl⟩ := Submodule.mem_sup.1 (hf n)
    rw [map_add, (Ideal.Quotient.eq_zero_iff_mem.2 hj), zero_add]
    exact Ideal.mem_map_of_mem _ hu
  rw [this] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.1 hmem

/-- The ideal generated by the variables in `K[[X]]`. -/
abbrev 𝔫 (K : Type u) [Field K] (N : ℕ) : Ideal (PS K N) := Ideal.span (Set.range MvPowerSeries.X)

theorem map_toAdicCompletion_𝔫 :
    Ideal.map (MvPowerSeries.toAdicCompletionAlgEquiv (Fin N) K : PS K N →+* _) (𝔫 K N) =
      Ideal.map (algebraMap (MvPolynomial (Fin N) K)
        (AdicCompletion (MvPolynomial.idealOfVars (Fin N) K) (MvPolynomial (Fin N) K)))
        (MvPolynomial.idealOfVars (Fin N) K) := by
  simp_rw [𝔫, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
  congr 2; ext1
  simp [AdicCompletion.algebraMap_apply, ← MvPolynomial.coe_X, MvPowerSeries.toAdicCompletion_coe]

theorem sub_truncTotal_mem_pow (n : ℕ) (f : PS K N) :
    f - ι K N (MvPowerSeries.truncTotal n f) ∈ 𝔫 K N ^ n := by
  set E := MvPowerSeries.toAdicCompletionAlgEquiv (Fin N) K with hE
  have hker : E (f - ι K N (MvPowerSeries.truncTotal n f)) ∈
      (AdicCompletion.eval (MvPolynomial.idealOfVars (Fin N) K) (MvPolynomial (Fin N) K) n).ker := by
    rw [LinearMap.mem_ker, map_sub, map_sub, AdicCompletion.eval_apply]
    have h2 : E (ι K N (MvPowerSeries.truncTotal n f)) =
        AdicCompletion.of (MvPolynomial.idealOfVars (Fin N) K) (MvPolynomial (Fin N) K)
          (MvPowerSeries.truncTotal n f) :=
      MvPowerSeries.toAdicCompletion_coe _
    rw [h2, AdicCompletion.eval_of, sub_eq_zero]
    exact MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal (p := f)
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (MvPolynomial.idealOfVars_fg _ _),
    Ideal.smul_top_eq_map] at hker
  have hmap : Ideal.map (E : PS K N →+* _) (𝔫 K N ^ n) = Ideal.map (algebraMap
      (MvPolynomial (Fin N) K) (AdicCompletion (MvPolynomial.idealOfVars (Fin N) K)
        (MvPolynomial (Fin N) K))) (MvPolynomial.idealOfVars (Fin N) K ^ n) := by
    rw [Ideal.map_pow, Ideal.map_pow, hE, map_toAdicCompletion_𝔫]
  have hu : E (f - ι K N (MvPowerSeries.truncTotal n f)) ∈ Ideal.map (E : PS K N →+* _) (𝔫 K N ^ n) := by
    rw [hmap]; exact hker
  obtain ⟨w, hw, hwu⟩ := (Ideal.mem_map_iff_of_surjective _ E.surjective).1 hu
  have : w = f - ι K N (MvPowerSeries.truncTotal n f) := E.injective hwu
  exact this ▸ hw

theorem hcPoly_truncTotal (i n : ℕ) (f : PS K N) :
    MvPolynomial.homogeneousComponent i (MvPowerSeries.truncTotal n f) =
      if i < n then comp i f else 0 := by
  ext m
  simp only [comp, MvPolynomial.coeff_homogeneousComponent]
  by_cases hi : i < n
  · rw [if_pos hi, MvPolynomial.coeff_homogeneousComponent]
    by_cases hm : Finsupp.degree m = i
    · rw [if_pos hm, if_pos hm, MvPowerSeries.coeff_truncTotal _ (by omega),
        MvPowerSeries.coeff_truncTotal _ (by omega)]
    · rw [if_neg hm, if_neg hm]
  · rw [if_neg hi, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hm : Finsupp.degree m = i
    · rw [if_pos hm, MvPowerSeries.coeff_truncTotal_eq_zero _ (by omega)]
    · rw [if_neg hm]

theorem truncTotal_mem {q : Ideal (MvPolynomial (Fin N) K)} (hq : q.IsHomogeneous (grading K N))
    {f : PS K N} (hf : f ∈ Pset q) (n : ℕ) : MvPowerSeries.truncTotal n f ∈ q := by
  rw [← MvPolynomial.sum_homogeneousComponent (MvPowerSeries.truncTotal n f)]
  refine q.sum_mem fun i _ => ?_
  rw [hcPoly_truncTotal]
  split_ifs
  · exact hf i
  · exact q.zero_mem

theorem Pset_le_map {q : Ideal (MvPolynomial (Fin N) K)} (hq : q.IsHomogeneous (grading K N)) :
    Pset q ≤ q.map (ι K N) := by
  intro f hf
  refine mem_of_forall_mem_sup_pow (𝔫 K N) _ (IsAdicComplete.le_jacobson_bot _) f fun n => ?_
  refine Submodule.mem_sup.2 ⟨ι K N (MvPowerSeries.truncTotal n f),
    Ideal.mem_map_of_mem _ (truncTotal_mem hq hf n), _, sub_truncTotal_mem_pow n f, by ring⟩

end Irred

end KLOS.Bertini.Hartshorne.PN

end
