module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistFourier

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `translate_combination` (POS-Ξ X7)

* `eq_of_multiplier`: Fourier uniqueness for finite translate combinations of a continuous periodic function;
* `rsum`, `multiplier_eq`: the Fourier multiplier `Ŵ(m) = Σ_d w(d) c_d(m)` of the translate combination
  equals `A_o ± A_e` for `gcd(m, N) = 1` (given the Ramanujan sum `c_d(m) = μ(d)` for `gcd(m,d) = 1`).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open CuspFourierPhase MeasureTheory Set
open TernaryThetaCosetTranslation (e)
open scoped Classical

/-! ### Fourier uniqueness for finite translate combinations -/

lemma coeff_finset {α : Type*} (s : Finset α) (w : α → ℂ) (r : α → ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hp : Function.Periodic f 1) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x => ∑ a ∈ s, w a * f (x + r a)) n =
      (∑ a ∈ s, w a * phase n (r a)) * UnitIntervalFourier.coeff f n := by
  have := GaussTwistFourier.coeff_finite (ι := s) (fun a => w a) (fun a => r a) hf hp n
  have e1 : (fun x => ∑ a : s, w a * f (x + r a)) = fun x => ∑ a ∈ s, w a * f (x + r a) :=
    funext fun x => Finset.sum_coe_sort s (fun a => w a * f (x + r a))
  rw [e1, Finset.sum_coe_sort s (fun a => w a * phase n (r a))] at this
  exact this

/-- Two finite translate combinations of a continuous 1-periodic `f` agree as soon as their Fourier
multipliers agree on the frequencies where `f` has a nonzero coefficient. -/
theorem eq_of_multiplier {α β : Type*} (s : Finset α) (w : α → ℂ) (r : α → ℝ)
    (s' : Finset β) (w' : β → ℂ) (r' : β → ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hp : Function.Periodic f 1)
    (h : ∀ n : ℤ, UnitIntervalFourier.coeff f n ≠ 0 →
      ∑ a ∈ s, w a * phase n (r a) = ∑ b ∈ s', w' b * phase n (r' b)) (x : ℝ) :
    ∑ a ∈ s, w a * f (x + r a) = ∑ b ∈ s', w' b * f (x + r' b) := by
  set g1 : ℝ → ℂ := fun x => ∑ a ∈ s, w a * f (x + r a) with hg1
  set g2 : ℝ → ℂ := fun x => ∑ b ∈ s', w' b * f (x + r' b) with hg2
  have hc1 : Continuous g1 :=
    continuous_finset_sum _ fun a _ => continuous_const.mul (hf.comp (continuous_id.add continuous_const))
  have hc2 : Continuous g2 :=
    continuous_finset_sum _ fun a _ => continuous_const.mul (hf.comp (continuous_id.add continuous_const))
  have hp1 : Function.Periodic g1 1 := fun x => by
    simp only [hg1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [add_right_comm, hp]
  have hp2 : Function.Periodic g2 1 := fun x => by
    simp only [hg2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [add_right_comm, hp]
  have hz := PeriodicFourierReconstruction.eq_zero (f := fun x => g1 x - g2 x) (hc1.sub hc2) (hp1.sub hp2) (fun n => by
    show UnitIntervalFourier.coeff (fun x => g1 x - g2 x) n = 0
    have hcoeff : UnitIntervalFourier.coeff (fun x => g1 x - g2 x) n =
        UnitIntervalFourier.coeff g1 n - UnitIntervalFourier.coeff g2 n := by
      unfold UnitIntervalFourier.coeff
      simp_rw [mul_sub]
      apply MeasureTheory.integral_sub
      · exact ((smooth (-n)).continuous.mul hc1).integrableOn_Icc.mono_set Ico_subset_Icc_self
      · exact ((smooth (-n)).continuous.mul hc2).integrableOn_Icc.mono_set Ico_subset_Icc_self
    rw [hcoeff, hg1, hg2, coeff_finset s w r hf hp, coeff_finset s' w' r' hf hp]
    by_cases hc : UnitIntervalFourier.coeff f n = 0
    · simp [hc]
    · rw [h n hc, sub_self])
  have := congr_fun hz x
  simpa [sub_eq_zero] using this

/-! ### The Fourier multiplier -/

variable (N : ℕ) [NeZero N]

/-- The Ramanujan sum `c_d(m) = Σ_{u < d, (u,d)=1} e(−u m / d)`. -/
def rsum (d : ℕ) (m : ℤ) : ℂ :=
  ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d), e (-((u : ℝ) * m / d))

lemma rsum_two_mul {d : ℕ} (hd : Odd d) (m : ℤ) : rsum (2 * d) (2 * m) = rsum d m := by
  have hd0 : 0 < d := hd.pos
  have hd2 : d % 2 = 1 := Nat.odd_iff.mp hd
  have hodd_of : ∀ u, Nat.Coprime u (2 * d) → Odd u := fun u hu =>
    Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 d) hu)
  unfold rsum
  refine Finset.sum_nbij' (fun u => u % d) (fun v => if Odd v then v else v + d) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
    refine ⟨Nat.mod_lt _ hd0, ?_⟩
    have h1 : Nat.Coprime u d := Nat.Coprime.coprime_dvd_right (dvd_mul_left d 2) hu.2
    have : Nat.gcd (u % d) d = 1 := by rw [← Nat.gcd_rec]; exact h1.symm
    exact this
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
    have hv2 : Nat.Coprime (if Odd v then v else v + d) d := by
      split_ifs
      · exact hv.2
      · exact Nat.coprime_add_self_left.mpr hv.2
    have hodd : Odd (if Odd v then v else v + d) := by
      split_ifs with h
      · exact h
      · exact (Nat.not_odd_iff_even.mp h).add_odd hd
    refine ⟨?_, Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hodd) hv2⟩
    split_ifs <;> omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    have hu2 : u % 2 = 1 := Nat.odd_iff.mp (hodd_of u hu.2)
    by_cases h : u < d
    · simp only [Nat.mod_eq_of_lt h]
      simp [Nat.odd_iff, hu2]
    · have h' : u % d = u - d := by
        rw [Nat.mod_eq_sub_mod (not_lt.mp h), Nat.mod_eq_of_lt (by omega)]
      have hn : ¬ Odd (u - d) := by rw [Nat.odd_iff]; omega
      simp only [h', hn, if_false]
      omega
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    split_ifs
    · exact Nat.mod_eq_of_lt hv.1
    · rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hv.1
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    apply TernaryThetaCosetTranslation.e_eq_of_integral_sub
    have hu' : (u : ℝ) = ((u % d : ℕ) : ℝ) + d * ((u / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div u d).symm
    generalize u / d = k at hu' ⊢
    refine ⟨-((k : ℤ) * m), ?_⟩
    have hd' : (d : ℝ) ≠ 0 := by positivity
    push_cast
    rw [hu']
    field_simp
    ring

/-- The Ramanujan sum evaluation `c_d(m) = μ(d)` for `gcd(m,d) = 1` (X6b), as a hypothesis-shaped predicate. -/
def RamanujanCoprime : Prop :=
  ∀ d : ℕ, 0 < d → ∀ m : ℤ, IsCoprime m (d : ℤ) → rsum d m = ((ArithmeticFunction.moebius d : ℤ) : ℂ)

lemma odd_dvd_of_dvd_four_mul {d N : ℕ} (hd : Odd d) (h : d ∣ 4 * N) : d ∣ N := by
  have hc : Nat.Coprime d (2 ^ 2) := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hd)
  exact (Nat.Coprime.dvd_of_dvd_mul_left hc (by rw [show 2 ^ 2 * N = 4 * N by ring]; exact h))

lemma phase_eq_e (m : ℤ) (u d : ℕ) : phase m (-((u : ℝ) / d)) = e (-((u : ℝ) * m / d)) := by
  unfold phase frequency e
  congr 1
  push_cast
  ring

variable {N}

lemma translate_term_eq (hram : RamanujanCoprime) (m : ℤ) (hm : IsCoprime m (N : ℤ)) {d : ℕ}
    (hd : d ∈ (4 * N).divisors) :
    (wLocal N d : ℂ) * rsum d m = (if Even d ∧ Even m then -1 else 1) *
      ((((ArithmeticFunction.moebius d : ℤ) : ℚ) ^ 2 / (Nat.totient d : ℚ) * innerSum N d : ℚ) : ℂ) := by
  have hdN : d ∣ 4 * N := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hcop : ∀ d' : ℕ, d' ∣ N → IsCoprime m (d' : ℤ) := fun d' h =>
    hm.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr h)
  by_cases hdo : Odd d
  · have h1 := hram d hd0 m (hcop d (odd_dvd_of_dvd_four_mul hdo hdN))
    have : ¬ Even d := Nat.not_even_iff_odd.mpr hdo
    rw [h1]
    simp only [this, false_and, if_false, one_mul, wLocal]
    push_cast
    ring
  · have hev : Even d := Nat.not_odd_iff_even.mp hdo
    by_cases hμ : ArithmeticFunction.moebius d = 0
    · simp [wLocal, hμ]
    · have hsq : Squarefree d := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
      obtain ⟨d', hd'⟩ := hev.two_dvd
      have hd'odd : Odd d' := by
        by_contra h
        have h2 : Even d' := Nat.not_odd_iff_even.mp h
        obtain ⟨c, hc⟩ := h2
        have := hsq 2 ⟨c, by omega⟩
        simp at this
      have hd'N : d' ∣ N := odd_dvd_of_dvd_four_mul hd'odd
        (Dvd.dvd.trans (Dvd.intro_left 2 hd'.symm) hdN)
      have hcop2 : Nat.Coprime 2 d' := Nat.coprime_two_left.mpr hd'odd
      have hμd : ArithmeticFunction.moebius d = - ArithmeticFunction.moebius d' := by
        rw [hd', ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop2,
          ArithmeticFunction.moebius_apply_prime Nat.prime_two]
        ring
      have hφ : Nat.totient d = Nat.totient d' := by
        rw [hd', Nat.totient_mul hcop2, Nat.totient_two, one_mul]
      by_cases hme : Even m
      · obtain ⟨m', hm'⟩ := hme
        have hm2 : m = 2 * m' := by omega
        have hc' : IsCoprime m' (d' : ℤ) := by
          have := hcop d' hd'N
          rw [hm2] at this
          exact this.of_mul_left_right
        have : rsum d m = ((ArithmeticFunction.moebius d' : ℤ) : ℂ) := by
          rw [hd', hm2, rsum_two_mul hd'odd, hram d' hd'odd.pos m' hc']
        rw [this]
        rw [if_pos ⟨hev, ⟨m', hm'⟩⟩]
        simp only [wLocal, hμd, hφ]
        push_cast
        ring
      · have hmo : Odd m := Int.not_even_iff_odd.mp hme
        have hc : IsCoprime m (d : ℤ) := by
          rw [hd']
          push_cast
          exact hmo.isCoprime_two.mul_right (hcop d' hd'N)
        rw [hram d hd0 m hc]
        simp only [wLocal, hme, and_false, if_false, one_mul]
        push_cast
        ring

/-- **The Fourier multiplier** `Ŵ(m) = Σ_d w(d) c_d(m) = A_o ± A_e` for `gcd(m, N) = 1`
(`+` for odd `m`, `−` for even `m`). -/
theorem multiplier_eq (hram : RamanujanCoprime) (m : ℤ) (hm : IsCoprime m (N : ℤ)) :
    ∑ d ∈ (4 * N).divisors, ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
      (wLocal N d : ℂ) * phase m (-((u : ℝ) / d)) =
    ((Ao N : ℚ) : ℂ) + (if Even m then -1 else 1) * ((Ae N : ℚ) : ℂ) := by
  have h1 : ∀ d ∈ (4 * N).divisors, ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
      (wLocal N d : ℂ) * phase m (-((u : ℝ) / d)) = (if Even d ∧ Even m then -1 else 1) *
      ((((ArithmeticFunction.moebius d : ℤ) : ℚ) ^ 2 / (Nat.totient d : ℚ) * innerSum N d : ℚ) : ℂ) := by
    intro d hd
    rw [← translate_term_eq hram m hm hd, rsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [phase_eq_e]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter_add_sum_filter_not _ Odd]
  congr 1
  · rw [Ao]
    push_cast
    refine Finset.sum_congr rfl fun d hd => ?_
    have : ¬ Even d := Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hd).2
    simp [this]
  · rw [Ae]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun d hd => ?_
    · ext d; simp [Nat.not_odd_iff_even]
    · have : Even d := (Finset.mem_filter.mp hd).2
      simp [this]

/-! ### The Gauss twist -/

lemma isCoprime_of_isUnit_intCast {q : ℕ} [NeZero q] {n : ℤ} (h : IsUnit (n : ZMod q)) :
    IsCoprime n (q : ℤ) := by
  obtain ⟨u, hu⟩ := h
  have hb : (n : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← hu]; exact u.mul_inv
  have h0 : ((n * ((((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) - 1 : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, hb, sub_self]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
  exact ⟨((((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ), -c, by linear_combination hc⟩

lemma transl_eq (t : ℝ) (H : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    transl t H z = H (UpperHalfPlane.ofComplex (⟨z.re + t, z.im⟩ : ℂ)) := by
  unfold transl
  congr 2
  apply Complex.ext <;> simp

/-- **Fourier uniqueness for the Gauss twist.**  If the multiplier of a finite translate combination agrees
with that of `combo` at all `n` coprime to `q²`, then the two combinations of `twistFun B k` agree. -/
theorem combo_eq_of_multiplier {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)
    {β : Type*} (s' : Finset β) (w' : β → ℂ) (r' : β → ℝ)
    (h : ∀ n : ℤ, IsCoprime n ((q * q : ℕ) : ℤ) →
      ∑ d ∈ (4 * (q * q)).divisors, ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
        (wLocal (q * q) d : ℂ) * phase n (-((u : ℝ) / d)) = ∑ b ∈ s', w' b * phase n (r' b))
    (z : UpperHalfPlane) :
    combo (q * q) (twistFun B k) z = ∑ b ∈ s', w' b * transl (r' b) (twistFun B k) z := by
  have hy : 0 < z.im := z.im_pos
  have hc := (B.e k).property
  set f : ℝ → ℂ := fun x => twistFun B k (UpperHalfPlane.ofComplex (⟨x, z.im⟩ : ℂ)) with hf
  have hfc : Continuous f :=
    (FiniteTranslationDecay.smooth_slice
      (OriginalGaussTwist.smooth χ (B.vector k) (B.lam k) (B.he k)) hy).continuous
  have hfp : Function.Periodic f 1 :=
    OriginalGaussTwistFourier.periodic χ (B.vector k) (B.lam k) (B.he k) hc z.im hy
  have hvan : ∀ n : ℤ, UnitIntervalFourier.coeff f n ≠ 0 → IsCoprime n ((q * q : ℕ) : ℤ) := by
    intro n hn
    have h1 := GaussTwistFourier.coefficient χ hχ
      (FrickeSmoothRepresentative.function χ (B.vector k) (B.lam k) (B.he k))
      (FrickeSmoothRepresentative.smooth χ (B.vector k) (B.lam k) (B.he k)) hy
      (OriginalCanonicalFourier.periodic χ (B.vector k) (B.lam k) (B.he k) hc z.im hy) n
    have h2 : χ (n : ZMod q) ≠ 0 := by
      intro h0
      apply hn
      change SmoothInfinityCoefficient.coefficient (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) n z.im = 0
      change SmoothInfinityCoefficient.coefficient (GaussTwist.apply χ _) n z.im = 0
      rw [h1, h0, zero_mul]
    have h3 : IsUnit (n : ZMod q) := by
      by_contra hnu
      exact h2 (χ.map_nonunit hnu)
    have h4 := isCoprime_of_isUnit_intCast h3
    push_cast
    exact h4.mul_right h4
  have hL : combo (q * q) (twistFun B k) z = ∑ p ∈ (4 * (q * q)).divisors.sigma
      (fun d => (Finset.range d).filter (fun u => Nat.Coprime u d)),
      (wLocal (q * q) p.1 : ℂ) * f (z.re + -((p.2 : ℝ) / p.1)) := by
    simp only [combo, Finset.sum_sigma', transl_eq, hf]
  have hR : ∑ b ∈ s', w' b * transl (r' b) (twistFun B k) z = ∑ b ∈ s', w' b * f (z.re + r' b) := by
    simp only [transl_eq, hf]
  rw [hL, hR]
  refine eq_of_multiplier _ _ _ s' w' r' hfc hfp (fun n hn => ?_) z.re
  rw [← h n (hvan n hn), Finset.sum_sigma']

end DirichletWeylBound.POS.Unit.Xi
