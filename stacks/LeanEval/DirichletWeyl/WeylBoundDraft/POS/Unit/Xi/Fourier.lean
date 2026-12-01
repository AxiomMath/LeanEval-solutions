module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.TranslateAux

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ X6, X7: Ramanujan sums and the translate combination (BLUEPRINT-POS-R7.md §3.4)

* X6 `ramanujan_avg`, `ramanujan_coprime` (search Mathlib/repo for Ramanujan sums first).
* X7 `translate_combination`: `Σ w(u/d) F(· − u/d) = (A_o ± A_e)…` for the Gauss twist `F` (Fourier uniqueness, `GaussTwistFourier`).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open TernaryThetaPrincipalDomain (domain coveringDegree)
open scoped Classical

lemma e_nat_div_eq_pow (j m : ℕ) (hm : m ≠ 0) :
    e ((j : ℝ) / m) = (Complex.exp (2 * Real.pi * Complex.I / m)) ^ j := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- Sum of `e(j/m)` over a full period. -/
lemma sum_range_e_div (m : ℕ) (hm : m ≠ 0) :
    ∑ j ∈ Finset.range m, e ((j : ℝ) / m) = if m = 1 then 1 else 0 := by
  simp_rw [e_nat_div_eq_pow _ m hm]
  split_ifs with h
  · subst h; simp
  · exact (Complex.isPrimitiveRoot_exp m hm).geom_sum_eq_zero (by omega)

lemma sum_moebius_divisors (n : ℕ) :
    ∑ k ∈ n.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at h
  simpa [ArithmeticFunction.one_apply] using h

lemma sum_range_dvd_e_div (d k : ℕ) (hk : k ∣ d) (hd : d ≠ 0) :
    ∑ x ∈ (Finset.range d).filter (fun x => k ∣ x), e ((x : ℝ) / d) =
      if d / k = 1 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := hk
  have hk0 : k ≠ 0 := left_ne_zero_of_mul hd
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hd
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  rw [Nat.mul_div_cancel_left _ hkpos, ← sum_range_e_div m hm0]
  symm
  refine Finset.sum_bij (fun j _ => k * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by nlinarith, dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hkpos h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hx, j, rfl⟩ := hx
    exact ⟨j, by simp only [Finset.mem_range]; nlinarith, rfl⟩
  · intro j _
    congr 1
    push_cast
    field_simp

/-- Ramanujan sum in `range` form. -/
lemma sum_coprime_e_div (d : ℕ) (hd : d ≠ 0) :
    ∑ x ∈ (Finset.range d).filter (fun x => Nat.Coprime x d), e ((x : ℝ) / d) =
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
  have h1 : ∀ x : ℕ, (if Nat.Coprime x d then (1 : ℂ) else 0) =
      ∑ k ∈ d.divisors.filter (fun k => k ∣ x), ((ArithmeticFunction.moebius k : ℤ) : ℂ) := by
    intro x
    have : d.divisors.filter (fun k => k ∣ x) = (Nat.gcd x d).divisors := by
      ext k
      simp [Nat.dvd_gcd_iff, hd, and_comm]
    rw [this, sum_moebius_divisors]
  have h2 : ∑ x ∈ (Finset.range d).filter (fun x => Nat.Coprime x d), e ((x : ℝ) / d) =
      ∑ x ∈ Finset.range d, ∑ k ∈ d.divisors.filter (fun k => k ∣ x),
        ((ArithmeticFunction.moebius k : ℤ) : ℂ) * e ((x : ℝ) / d) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← h1]
    split_ifs <;> simp
  rw [h2]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have h3 : ∀ k ∈ d.divisors, ∑ x ∈ Finset.range d, (if k ∣ x then
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) * e ((x : ℝ) / d) else 0) =
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) * (if d / k = 1 then 1 else 0) := by
    intro k hk
    rw [Nat.mem_divisors] at hk
    rw [← sum_range_dvd_e_div d k hk.1 hd, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h3, Finset.sum_eq_single d]
  · simp [Nat.div_self (Nat.pos_of_ne_zero hd)]
  · intro k hk hkd
    have hk' := Nat.mem_divisors.1 hk
    have : d / k ≠ 1 := by
      intro h
      apply hkd
      have := Nat.div_mul_cancel hk'.1
      rw [h] at this
      omega
    simp [this]
  · intro h; exact absurd (Nat.mem_divisors.2 ⟨dvd_rfl, hd⟩) h

/-- Averaging along a surjective homomorphism of finite groups. -/
lemma card_mul_sum_comp {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    [DecidableEq H] (π : G →* H) (hπ : Function.Surjective π) (f : H → ℂ) :
    (Fintype.card H : ℂ) * ∑ a : G, f (π a) = (Fintype.card G : ℂ) * ∑ b : H, f b := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ b : H, (Finset.univ.filter (fun a => π a = b)).card = c :=
    ⟨_, fun b => MonoidHom.card_fiber_eq_of_mem_range π (hπ b) (hπ 1)⟩
  have hG : Fintype.card G = Fintype.card H * c := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp [hc, mul_comm]
  have h1 : ∑ a : G, f (π a) = ∑ b : H, (c : ℂ) * f b := by
    rw [← Finset.sum_fiberwise Finset.univ π (fun a => f (π a))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f b) (fun a ha => by
      rw [(Finset.mem_filter.1 ha).2]), Finset.sum_const, hc, nsmul_eq_mul]
  rw [h1, ← Finset.mul_sum, hG]
  push_cast
  ring

lemma e_intCast_div (d : ℕ) [NeZero d] (n : ℤ) :
    e ((n : ℝ) / d) = e (((n : ZMod d).val : ℝ) / d) := by
  apply TernaryThetaCosetTranslation.e_eq_of_integral_sub
  refine ⟨n / (d : ℤ), ?_⟩
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h1 := Int.emod_add_mul_ediv n (d : ℤ)
  have h2 : (((n : ZMod d).val : ℕ) : ℤ) = n % d := ZMod.val_intCast n
  have h3 : ((((n : ZMod d).val : ℕ) : ℤ) : ℝ) + (d : ℝ) * ((n / (d : ℤ) : ℤ) : ℝ) = n := by
    rw [h2]; exact_mod_cast h1
  push_cast at h3
  field_simp
  linarith

lemma sum_units_val_eq (d : ℕ) [NeZero d] (g : ℕ → ℂ) :
    ∑ a : (ZMod d)ˣ, g (a : ZMod d).val =
      ∑ x ∈ (Finset.range d).filter (fun x => Nat.Coprime x d), g x := by
  refine Finset.sum_bij (fun a _ => (a : ZMod d).val) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime a⟩
  · intro a _ b _ h
    exact Units.ext (ZMod.val_injective _ h)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨ZMod.unitOfCoprime x hx.2, Finset.mem_univ _, ?_⟩
    simp [ZMod.val_natCast_of_lt hx.1]
  · intro a _; rfl

/-- **X6a** helper: the Ramanujan sum `c_d(m)` is `μ(d)` for `m` coprime to `d`. -/
def ramanujanSum (d : ℕ) [NeZero d] (m : ℤ) : ℂ :=
  ∑ a : (ZMod d)ˣ, e (((a : ZMod d).val : ℝ) * (m : ℝ) / d)

/-- **X6b (ramanujan_coprime).**  `c_d(m) = μ(d)` if `gcd(m,d) = 1`. -/
theorem ramanujan_coprime (d : ℕ) [NeZero d] (m : ℤ) (hm : IsCoprime m (d : ℤ)) :
    ramanujanSum d m = ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
  have hu : IsUnit (m : ZMod d) := by
    obtain ⟨a, b, h⟩ := hm
    have := congrArg (Int.cast : ℤ → ZMod d) h
    simp at this
    exact IsUnit.of_mul_eq_one (a : ZMod d) (by rw [mul_comm]; exact this)
  set mu : (ZMod d)ˣ := hu.unit
  have h1 : ∀ a : (ZMod d)ˣ, e (((a : ZMod d).val : ℝ) * (m : ℝ) / d) =
      e ((((a * mu : (ZMod d)ˣ) : ZMod d).val : ℝ) / d) := by
    intro a
    have := e_intCast_div d (((a : ZMod d).val : ℤ) * m)
    push_cast at this
    rw [show ((a : ZMod d).val : ℝ) * (m : ℝ) / d = ((a : ZMod d).val : ℝ) * (m : ℝ) / d from rfl]
    rw [this]
    simp [mu]
  unfold ramanujanSum
  rw [Finset.sum_congr rfl fun a _ => h1 a]
  rw [Fintype.sum_equiv (Equiv.mulRight mu) (fun a => e ((((a * mu : (ZMod d)ˣ) : ZMod d).val : ℝ) / d))
    (fun b => e (((b : ZMod d).val : ℝ) / d)) (fun a => rfl)]
  rw [sum_units_val_eq d (fun x => e ((x : ℝ) / d))]
  exact sum_coprime_e_div d (NeZero.ne d)

/-- **X6a (ramanujan_avg).**  For `d ∣ 4N` and `gcd(u,d) = 1`: `R(u/d) = (1/φ(4N)) Σ_{a ∈ (ℤ/4N)ˣ} e(−a u/d) = μ(d)/φ(d)`
(the reduction `(ℤ/4N)ˣ → (ℤ/d)ˣ` is onto with fibres of equal size; classical Ramanujan sum `c_d(u) = μ(d)` for `(u,d)=1`). -/
theorem ramanujan_avg (N : ℕ) [NeZero N] (d : ℕ) (hd : d ∣ 4 * N) (u : ℤ) (hud : IsCoprime u (d : ℤ)) :
    ramanujanAvg N ((u : ℚ) / d) = ((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ) := by
  have hd0 : d ≠ 0 := fun h => by
    subst h; exact NeZero.ne N (by simpa using hd)
  haveI : NeZero d := ⟨hd0⟩
  have hdM : d ∣ period N := hd
  haveI : NeZero (period N) := ⟨by unfold period; exact Nat.mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  let π := ZMod.unitsMap hdM
  have hπ : Function.Surjective π := ZMod.unitsMap_surjective hdM
  have key : ∀ a : (ZMod (period N))ˣ,
      e (-(((a : ZMod (period N)).val : ℝ) * (((u : ℚ) / d : ℚ) : ℝ))) =
        e ((((π a : (ZMod d)ˣ) : ZMod d).val : ℝ) * ((-u : ℤ) : ℝ) / d) := by
    intro a
    have h1 := e_intCast_div d (((a : ZMod (period N)).val : ℤ) * (-u))
    have h2 := e_intCast_div d ((((π a : (ZMod d)ˣ) : ZMod d).val : ℤ) * (-u))
    have h3 : ((((a : ZMod (period N)).val : ℤ) * (-u) : ℤ) : ZMod d) =
        (((((π a : (ZMod d)ˣ) : ZMod d).val : ℤ) * (-u) : ℤ) : ZMod d) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_val]
      rfl
    rw [h3] at h1
    have h4 : (-(((a : ZMod (period N)).val : ℝ) * (((u : ℚ) / d : ℚ) : ℝ))) =
        ((((a : ZMod (period N)).val : ℤ) * (-u) : ℤ) : ℝ) / d := by
      push_cast
      field_simp
    rw [h4, h1, ← h2]
    push_cast
    rfl
  unfold ramanujanAvg
  rw [Finset.sum_congr rfl fun a _ => key a]
  have hc := card_mul_sum_comp π hπ
    (fun b : (ZMod d)ˣ => e (((b : ZMod d).val : ℝ) * ((-u : ℤ) : ℝ) / d))
  have hs : ∑ b : (ZMod d)ˣ, e (((b : ZMod d).val : ℝ) * ((-u : ℤ) : ℝ) / d) =
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) :=
    ramanujan_coprime d (-u) (by simpa using hud.neg_left)
  rw [hs] at hc
  have hH : (Fintype.card (ZMod d)ˣ : ℂ) = (Nat.totient d : ℂ) := by
    rw [ZMod.card_units_eq_totient]
  have hG : (Fintype.card (ZMod (period N))ˣ : ℂ) ≠ 0 := by
    rw [ZMod.card_units_eq_totient]
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
  have hH0 : (Nat.totient d : ℂ) ≠ 0 :=
    by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hd0)).ne'
  rw [hH] at hc
  field_simp
  linear_combination hc

/-- The Ramanujan sum `rsum d m = Σ_{u<d,(u,d)=1} e(−um/d)` of `TranslateAux` is `ramanujanSum d (−m)`. -/
theorem rsum_eq_ramanujanSum (d : ℕ) [NeZero d] (m : ℤ) : rsum d m = ramanujanSum d (-m) := by
  unfold rsum ramanujanSum
  symm
  refine Finset.sum_bij (fun a _ => (a : ZMod d).val) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime a⟩
  · intro a _ b _ h
    exact Units.ext (ZMod.val_injective d h)
  · intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
    refine ⟨ZMod.unitOfCoprime u hu2, Finset.mem_univ _, ?_⟩
    simp [ZMod.val_natCast_of_lt (Finset.mem_range.mp hu1)]
  · intro a _
    congr 1
    push_cast
    ring

/-- `c_d(m) = μ(d)` for `gcd(m,d) = 1`, in the form used by the multiplier computation. -/
theorem ramanujanCoprime_rsum : RamanujanCoprime := by
  intro d hd m hm
  haveI : NeZero d := ⟨hd.ne'⟩
  rw [rsum_eq_ramanujanSum]
  exact ramanujan_coprime d (-m) hm.neg_left

lemma phase_half (n : ℤ) : CuspFourierPhase.phase n (1 / 2) = if Even n then 1 else -1 := by
  have : CuspFourierPhase.phase n (1 / 2) = (-1 : ℂ) ^ n := by
    unfold CuspFourierPhase.phase CuspFourierPhase.frequency
    rw [show (2 * Real.pi * Complex.I * (n : ℂ) * (((1 / 2 : ℝ)) : ℂ)) = (n : ℂ) * (Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [this]
  split_ifs with h
  · exact h.neg_one_zpow
  · exact (Int.not_even_iff_odd.mp h).neg_one_zpow

lemma transl_zero (H : ℍ → ℂ) : transl 0 H = H := by
  funext z
  rw [transl_eq]
  congr 1
  rw [add_zero]
  exact (UpperHalfPlane.ofComplex_apply z)

/-- **X7 (translate_combination).**  For the Gauss twist `F = u ⊗ χ` (`χ` primitive mod `q`, `q` odd or `4 ∣ q`, `N = q²`):
 * `4 ∣ q`:  `Σ_{d∣4N}Σ_{(u,d)=1} w(u/d) F(· − u/d) = (A_o + A_e) · F`;
 * `q` odd:  `… = (A_o − A_e) F + 2A_e F^{odd}`, `F^{odd}(z) = (F z − F(z + ½))/2`.
Proof: compare Fourier coefficients (uniqueness; `OriginalGaussTwistFourier.coefficient`); the multiplier of `ρ_F(m)` is
`Ŵ(m) = Σ_{d∣4N} w(d) c_d(m)`, and `ρ_F(m) = 0` for `gcd(m,q) > 1` (`χ(m) = 0`) so only `gcd(m,N) = 1` matter, where
`c_d(m) = μ(d)` for odd `d` (X6b), and for even `d` the factor depends on the parity of `m` only (`d` even ⇒ `m` odd for 4∣q).
R7 §3.4 (checked numerically for `q ∈ {1,3,5,9,15,12,20,45,36}`). -/
theorem translate_combination {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hq : Odd q ∨ 4 ∣ q) (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    (4 ∣ q → combo (q * q) (twistFun B k) = fun z => (((Ao (q * q) + Ae (q * q) : ℚ) : ℝ) : ℂ) * twistFun B k z) ∧
    (Odd q → combo (q * q) (twistFun B k) = fun z =>
      (((Ao (q * q) - Ae (q * q) : ℚ) : ℝ) : ℂ) * twistFun B k z +
        2 * (((Ae (q * q) : ℚ) : ℝ) : ℂ) * ((twistFun B k z - transl (1 / 2) (twistFun B k) z) / 2)) := by
  have hram := ramanujanCoprime_rsum
  refine ⟨fun h4 => funext fun z => ?_, fun hodd => funext fun z => ?_⟩
  · rw [combo_eq_of_multiplier hχ B k (Finset.univ : Finset Unit)
      (fun _ => (((Ao (q * q) + Ae (q * q) : ℚ) : ℝ) : ℂ)) (fun _ => 0) ?_ z]
    · simp [transl_zero]
    · intro n hn
      have hq : IsCoprime n (q : ℤ) :=
        hn.of_isCoprime_of_dvd_right (by push_cast; exact dvd_mul_right _ _)
      have h2 : IsCoprime n 2 := hq.of_isCoprime_of_dvd_right
        (Int.natCast_dvd_natCast.mpr ((by norm_num : 2 ∣ 4).trans h4))
      have hodd : ¬ Even n := Int.not_even_iff_odd.mpr (Int.isCoprime_two_right.mp h2)
      rw [multiplier_eq hram n hn]
      simp [hodd, CuspFourierPhase.phase, CuspFourierPhase.frequency]
  · rw [combo_eq_of_multiplier hχ B k (Finset.univ : Finset (Fin 2))
      ![(((Ao (q * q) : ℚ) : ℝ) : ℂ), -(((Ae (q * q) : ℚ) : ℝ) : ℂ)] ![0, 1 / 2] ?_ z]
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, transl_zero]
      push_cast
      ring
    · intro n hn
      rw [multiplier_eq hram n hn]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, phase_half]
      by_cases hn2 : Even n
      · simp [hn2, CuspFourierPhase.phase, CuspFourierPhase.frequency]
      · simp [hn2, CuspFourierPhase.phase, CuspFourierPhase.frequency]

end DirichletWeylBound.POS.Unit.Xi
