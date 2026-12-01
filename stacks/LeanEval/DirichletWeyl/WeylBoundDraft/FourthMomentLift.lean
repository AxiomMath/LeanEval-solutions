module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ImprimitiveBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.Cases
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.FourthMomentLift

open Complex MeasureTheory

local instance primitiveFintype (q : ℕ) [NeZero q] :
    Fintype {χ : DirichletCharacter ℂ q // χ.IsPrimitive} := Fintype.ofFinite _

local instance nonprincipalPrimitiveFintype (q : ℕ) [NeZero q] :
    Fintype {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1} := Fintype.ofFinite _

local instance divisorNeZero {q : ℕ} [NeZero q] (d : {d : ℕ // d ∈ q.divisors}) :
    NeZero d.1 := by
  refine ⟨fun he => (NeZero.ne q) ?_⟩
  have hd := (Nat.mem_divisors.mp d.2).1
  rw [he] at hd
  simpa using hd

/-- The primitive nonprincipal fourth-moment input, with constants uniform in modulus. -/
def NonprincipalPrimitiveFourthBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
    (∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1},
      ∫ t in -T..T, ‖χ.1.LFunction (1 / 2 + I * t)‖ ^ 4) ≤
        C * ((q : ℝ) * T) ^ (1 + ε)

/-- The separate modulus-one fourth-moment input. -/
def ZetaFourthBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    (∫ t in -T..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4) ≤ C * T ^ (1 + ε)

/-- The uniform primitive fourth moment including the principal character. -/
def PrimitiveFourthBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
    (∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive},
      ∫ t in -T..T, ‖χ.1.LFunction (1 / 2 + I * t)‖ ^ 4) ≤
        C * ((q : ℝ) * T) ^ (1 + ε)

/-- The all-character fourth moment with no conductor or primitivity restrictions. -/
def AllCharacterFourthBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
    (∑ χ : DirichletCharacter ℂ q,
      ∫ t in -T..T, ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4) ≤
        C * ((q : ℝ) * T) ^ (1 + ε)

/-- At modulus one the primitive-character moment is exactly the zeta moment. -/
theorem primitive_moment_mod_one (T : ℝ) :
    (∑ χ : {χ : DirichletCharacter ℂ 1 // χ.IsPrimitive},
      ∫ t in -T..T, ‖χ.1.LFunction (1 / 2 + I * t)‖ ^ 4) =
        ∫ t in -T..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 := by
  classical
  let : Unique {χ : DirichletCharacter ℂ 1 // χ.IsPrimitive} :=
    { default := ⟨1, by
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]⟩
      uniq := fun χ => Subtype.ext (Subsingleton.elim _ _) }
  simp only [Fintype.sum_unique, DirichletCharacter.LFunction_modOne_eq]

/-- Every primitive character away from modulus one is nonprincipal. -/
def primitiveNonprincipalEquiv {q : ℕ} [NeZero q] (hq : q ≠ 1) :
    {χ : DirichletCharacter ℂ q // χ.IsPrimitive} ≃
      {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1} where
  toFun χ := ⟨χ.1, χ.2, fun hc => hq (modulus_eq_one_of_primitive_principal χ.2 hc)⟩
  invFun χ := ⟨χ.1, χ.2.1⟩
  left_inv _χ := rfl
  right_inv _χ := rfl

theorem primitive_moment_eq_nonprincipal {q : ℕ} [NeZero q] (hq : q ≠ 1) (T : ℝ) :
    (∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive},
      ∫ t in -T..T, ‖χ.1.LFunction (1 / 2 + I * t)‖ ^ 4) =
    ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1},
      ∫ t in -T..T, ‖χ.1.LFunction (1 / 2 + I * t)‖ ^ 4 :=
  (primitiveNonprincipalEquiv hq).sum_comp
    (fun χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive ∧ χ ≠ 1} =>
      ∫ t in -T..T, ‖χ.1.LFunction (1 / 2 + I * t)‖ ^ 4)

/-- The two genuine analytic inputs cover all primitive characters uniformly. -/
theorem primitiveFourthBound_of_inputs
    (hNP : NonprincipalPrimitiveFourthBound) (hZ : ZetaFourthBound) : PrimitiveFourthBound := by
  intro ε hε
  obtain ⟨A, hA, hNP⟩ := hNP ε hε
  obtain ⟨B, hB, hZ⟩ := hZ ε hε
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro q _ T hT
  by_cases hq : q = 1
  · subst q
    rw [primitive_moment_mod_one]
    simpa only [Nat.cast_one, one_mul] using
      (hZ T hT).trans (mul_le_mul_of_nonneg_right (show B ≤ A + B by linarith) (by positivity))
  · rw [primitive_moment_eq_nonprincipal hq]
    exact (hNP q T hT).trans
      (mul_le_mul_of_nonneg_right (show A ≤ A + B by linarith) (by positivity))

/-- The divisor-level primitive estimate absorbs the imprimitive and divisor-count losses. -/
theorem allCharacterFourthBound_of_primitive (hprim : PrimitiveFourthBound) :
    AllCharacterFourthBound := by
  intro ε hε
  obtain ⟨A, hA, hprim⟩ := hprim (ε / 2) (by positivity)
  obtain ⟨B, hB, hlift⟩ :=
    ImprimitiveBound.exists_all_fourth_le_of_primitive_bound (ε / 2) (by positivity)
  refine ⟨B * A, mul_pos hB hA, ?_⟩
  intro q _ T hT
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hT0 : 0 < T := by linarith
  have hQT : 0 < (q : ℝ) * T := mul_pos hq0 hT0
  have hcommon : ∀ d : {d : ℕ // d ∈ q.divisors},
      (∑ χ : {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive},
        ∫ t in -T..T, ‖χ.1.LFunction (1 / 2 + I * t)‖ ^ 4) ≤
          A * ((q : ℝ) * T) ^ (1 + ε / 2) := by
    intro d
    have hd : (d.1 : ℝ) ≤ q := by
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.mem_divisors.mp d.2).1
    exact (hprim d.1 T hT).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hd hT0.le)
        (by positivity)) hA.le)
  have hb := hlift q (-T) T (A * ((q : ℝ) * T) ^ (1 + ε / 2))
    (by linarith) (by positivity) hcommon
  have hqT : (q : ℝ) ≤ (q : ℝ) * T := by nlinarith
  calc
    _ ≤ B * (q : ℝ) ^ (ε / 2) * (A * ((q : ℝ) * T) ^ (1 + ε / 2)) := hb
    _ ≤ B * ((q : ℝ) * T) ^ (ε / 2) * (A * ((q : ℝ) * T) ^ (1 + ε / 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq0.le hqT (by positivity)) hB.le)
        (by positivity)
    _ = (B * A) * (((q : ℝ) * T) ^ (ε / 2) * ((q : ℝ) * T) ^ (1 + ε / 2)) := by ring
    _ = (B * A) * ((q : ℝ) * T) ^ (1 + ε) := by
      rw [← Real.rpow_add hQT]
      congr 2
      ring

/-- The nonprincipal and zeta moment inputs imply the all-character fourth moment. -/
theorem allCharacterFourthBound_of_inputs
    (hNP : NonprincipalPrimitiveFourthBound) (hZ : ZetaFourthBound) :
    AllCharacterFourthBound :=
  allCharacterFourthBound_of_primitive (primitiveFourthBound_of_inputs hNP hZ)

/-- There are at most `q` complex Dirichlet characters at nonzero modulus `q`. -/
theorem card_characters_le (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) ≤ q := by
  simpa only [Nat.card_eq_fintype_card] using
    (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q).le.trans (Nat.totient_le q)

/-- Every individual central fourth-power integrand is integrable on finite intervals. -/
theorem intervalIntegrable_central_fourth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (A B : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4) volume A B :=
  ImprimitiveBound.intervalIntegrable_central_fourth χ A B

end DirichletWeylBound.FourthMomentLift
