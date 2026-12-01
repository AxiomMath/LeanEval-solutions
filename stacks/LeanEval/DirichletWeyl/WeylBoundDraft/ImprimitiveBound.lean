module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DivisorBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnalyticBasics
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.ImprimitiveBound

open Complex MeasureTheory

local instance conductorNeZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

/-- Every omitted Euler factor costs at most two in the closed right half-plane. -/
theorem norm_euler_factor_le {M : ℕ} (χ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖1 - χ (p : ZMod M) * (p : ℂ) ^ (-s)‖ ≤ 2 := by
  have hpow : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le)
      (by simpa using neg_nonpos.mpr hs)
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖χ (p : ZMod M) * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ = 1 + ‖χ (p : ZMod M)‖ * ‖(p : ℂ) ^ (-s)‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + 1 * 1 := add_le_add le_rfl
      (mul_le_mul (χ.norm_le_one _) hpow (norm_nonneg _) (by norm_num))
    _ = 2 := by norm_num

/-- The exact change-of-level formula bounds the imprimitive Euler-factor loss. -/
theorem norm_changeLevel_le {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 ≤ s.re) (hs1 : χ ≠ 1 ∨ s ≠ 1) :
    ‖(DirichletCharacter.changeLevel hMN χ).LFunction s‖ ≤ (2 : ℝ) ^ N.primeFactors.card * ‖χ.LFunction s‖ := by
  rw [DirichletCharacter.LFunction_changeLevel hMN χ hs1, norm_mul, norm_prod]
  have hp : (∏ p ∈ N.primeFactors, ‖1 - χ (p : ZMod M) * (p : ℂ) ^ (-s)‖) ≤
      ∏ _p ∈ N.primeFactors, (2 : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro p hp; positivity
    · intro p hp
      exact norm_euler_factor_le χ (Nat.prime_of_mem_primeFactors hp) hs
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hp (norm_nonneg (χ.LFunction s))

/-- Uniform arbitrarily-small modulus loss from an inducing primitive L-function. -/
theorem exists_norm_LFunction_le_primitive (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), 0 ≤ s.re → s ≠ 1 →
      ‖χ.LFunction s‖ ≤ C * (q : ℝ) ^ ε * ‖χ.primitiveCharacter.LFunction s‖ := by
  obtain ⟨C, hC, h⟩ := exists_primeFactor_loss 2 ε (by norm_num) hε
  refine ⟨C, hC, ?_⟩
  intro q _ χ s hs hs1
  have hl := norm_changeLevel_le χ.conductor_dvd_level χ.primitiveCharacter hs (Or.inr hs1)
  rw [χ.changeLevel_primitiveCharacter] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (h q (NeZero.ne q)) (norm_nonneg _))

/-- Fourth powers retain any prescribed positive modulus loss. -/
theorem exists_central_fourth_le_primitive (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4 ≤
        C * (q : ℝ) ^ ε * ‖χ.primitiveCharacter.LFunction (1 / 2 + I * t)‖ ^ 4 := by
  obtain ⟨C, hC, h⟩ := exists_norm_LFunction_le_primitive (ε / 4) (by positivity)
  refine ⟨C ^ 4, pow_pos hC _, ?_⟩
  intro q _ χ t
  have hh := h q χ (1 / 2 + I * t) (by norm_num) (Submission.AnalyticBasics.critical_ne_one t)
  have hp := pow_le_pow_left₀ (norm_nonneg _) hh 4
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg q)] at hp
  have he : (ε / 4) * (4 : ℕ) = ε := by norm_num
  simpa only [he] using hp

/-- All central fourth powers are integrable on every finite interval. -/
theorem intervalIntegrable_central_fourth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (A B : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4) volume A B :=
  ((Submission.AnalyticBasics.continuous_critical_norm χ).pow 4).intervalIntegrable A B

/-- Actual finite-interval fourth moments transfer to the inducing primitive character. -/
theorem exists_fourth_integral_le_primitive (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (A B : ℝ), A ≤ B →
      (∫ t in A..B, ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4) ≤
        C * (q : ℝ) ^ ε *
          (∫ t in A..B, ‖χ.primitiveCharacter.LFunction (1 / 2 + I * t)‖ ^ 4) := by
  obtain ⟨C, hC, h⟩ := exists_central_fourth_le_primitive ε hε
  refine ⟨C, hC, ?_⟩
  intro q _ χ A B hAB
  have h1 := intervalIntegrable_central_fourth χ A B
  have h2 := (intervalIntegrable_central_fourth χ.primitiveCharacter A B).const_mul
    (C * (q : ℝ) ^ ε)
  have hm := intervalIntegral.integral_mono hAB h1 h2 (h q χ)
  simpa only [intervalIntegral.integral_const_mul] using hm

/-- A character is determined by its conductor and primitive inducing character. -/
theorem primitive_label_injective (q : ℕ) :
    Function.Injective (fun χ : DirichletCharacter ℂ q =>
      (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ d : ℕ, DirichletCharacter ℂ d)) := by
  classical
  let recover (p : Σ d : ℕ, DirichletCharacter ℂ d) : DirichletCharacter ℂ q :=
    if hd : p.1 ∣ q then DirichletCharacter.changeLevel hd p.2 else 1
  have hrec (χ : DirichletCharacter ℂ q) : recover ⟨χ.conductor, χ.primitiveCharacter⟩ = χ := by
    simp only [recover, dite_eq_left χ.conductor_dvd_level]
    exact χ.changeLevel_primitiveCharacter
  intro χ ψ h
  exact (hrec χ).symm.trans ((congrArg recover h).trans (hrec ψ))

local instance divisorNeZero {q : ℕ} [NeZero q] (d : {d : ℕ // d ∈ q.divisors}) :
    NeZero d.1 := by
  refine ⟨fun he => (NeZero.ne q) ?_⟩
  have hd := (Nat.mem_divisors.mp d.2).1
  rw [he] at hd
  simpa using hd

local instance primitiveFintype (d : ℕ) [NeZero d] :
    Fintype {ψ : DirichletCharacter ℂ d // ψ.IsPrimitive} := Fintype.ofFinite _

noncomputable def conductorDivisor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    {d : ℕ // d ∈ q.divisors} :=
  ⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩⟩

noncomputable def primitiveLabel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Σ d : {d : ℕ // d ∈ q.divisors}, {ψ : DirichletCharacter ℂ d.1 // ψ.IsPrimitive} :=
  ⟨conductorDivisor χ, ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩⟩

theorem primitiveLabel_injective {q : ℕ} [NeZero q] :
    Function.Injective (primitiveLabel (q := q)) := by
  intro χ ψ he
  apply primitive_label_injective q
  exact congrArg (fun p : Σ d : {d : ℕ // d ∈ q.divisors},
      {ψ : DirichletCharacter ℂ d.1 // ψ.IsPrimitive} =>
    (⟨p.1.1, p.2.1⟩ : Σ d : ℕ, DirichletCharacter ℂ d)) he

/-- Nonnegative primitive quantities can be summed once over the conductor divisors. -/
theorem sum_primitive_le_divisor_sum {q : ℕ} [NeZero q]
    (H : (d : {d : ℕ // d ∈ q.divisors}) → DirichletCharacter ℂ d.1 → ℝ)
    (hH : ∀ d ψ, 0 ≤ H d ψ) :
    (∑ χ : DirichletCharacter ℂ q, H (conductorDivisor χ) χ.primitiveCharacter) ≤
      ∑ d : {d : ℕ // d ∈ q.divisors},
        ∑ ψ : {ψ : DirichletCharacter ℂ d.1 // ψ.IsPrimitive}, H d ψ.1 := by
  classical
  have h := Finset.sum_le_sum_of_injOn (s := Finset.univ) (t := Finset.univ) (primitiveLabel (q := q))
    primitiveLabel_injective.injOn (Finset.subset_univ _)
    (fun χ _ => le_rfl)
    (fun p _ _ => hH p.1 p.2.1)
  simpa only [Fintype.sum_sigma, primitiveLabel] using h

/-- A uniform bound for primitive quantities at every conductor lifts with a divisor count. -/
theorem sum_primitive_le_card_mul {q : ℕ} [NeZero q]
    (H : (d : {d : ℕ // d ∈ q.divisors}) → DirichletCharacter ℂ d.1 → ℝ)
    (hH : ∀ d ψ, 0 ≤ H d ψ) (M : ℝ)
    (hM : ∀ d : {d : ℕ // d ∈ q.divisors},
      (∑ ψ : {ψ : DirichletCharacter ℂ d.1 // ψ.IsPrimitive}, H d ψ.1) ≤ M) :
    (∑ χ : DirichletCharacter ℂ q, H (conductorDivisor χ) χ.primitiveCharacter) ≤
      (q.divisors.card : ℝ) * M := by
  refine (sum_primitive_le_divisor_sum H hH).trans ?_
  calc
    _ ≤ ∑ _d : {d : ℕ // d ∈ q.divisors}, M := Finset.sum_le_sum (fun d _ => hM d)
    _ = _ := by simp

/-- Any common primitive fourth-moment bound over conductor divisors lifts at subpower cost. -/
theorem exists_all_fourth_le_of_primitive_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (A B M : ℝ), A ≤ B → 0 ≤ M →
      (∀ d : {d : ℕ // d ∈ q.divisors},
        (∑ ψ : {ψ : DirichletCharacter ℂ d.1 // ψ.IsPrimitive},
          ∫ t in A..B, ‖ψ.1.LFunction (1 / 2 + I * t)‖ ^ 4) ≤ M) →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in A..B, ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4) ≤ C * (q : ℝ) ^ ε * M := by
  obtain ⟨C, hC, h⟩ := exists_fourth_integral_le_primitive (ε / 2) (by positivity)
  obtain ⟨D, hD, hd⟩ := DivisorBound.exists_divisor_subpower (ε / 2) (by positivity)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro q _ A B M hAB hM hprim
  let H (d : {d : ℕ // d ∈ q.divisors}) (ψ : DirichletCharacter ℂ d.1) : ℝ :=
    ∫ t in A..B, ‖ψ.LFunction (1 / 2 + I * t)‖ ^ 4
  have hH (d : {d : ℕ // d ∈ q.divisors}) (ψ : DirichletCharacter ℂ d.1) : 0 ≤ H d ψ := by
    apply intervalIntegral.integral_nonneg hAB
    intro t ht
    positivity
  have hsum := sum_primitive_le_card_mul H hH M hprim
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
        C * (q : ℝ) ^ (ε / 2) * H (conductorDivisor χ) χ.primitiveCharacter := by
      apply Finset.sum_le_sum
      intro χ hχ
      exact h q χ A B hAB
    _ = C * (q : ℝ) ^ (ε / 2) *
        (∑ χ : DirichletCharacter ℂ q, H (conductorDivisor χ) χ.primitiveCharacter) := by
      rw [Finset.mul_sum]
    _ ≤ C * (q : ℝ) ^ (ε / 2) * ((q.divisors.card : ℝ) * M) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ C * (q : ℝ) ^ (ε / 2) * ((D * (q : ℝ) ^ (ε / 2)) * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd q (NeZero.pos q)) hM)
        (by positivity)
    _ = (C * D) * (q : ℝ) ^ ε * M := by
      have he : (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ ε := by
        rw [← Real.rpow_add (by exact_mod_cast NeZero.pos q)]
        congr 1
        ring
      calc
        _ = (C * D) * ((q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2)) * M := by ring
        _ = _ := by rw [he]

end DirichletWeylBound.ImprimitiveBound
