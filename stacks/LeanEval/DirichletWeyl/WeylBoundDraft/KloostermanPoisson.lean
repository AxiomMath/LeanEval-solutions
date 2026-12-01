module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MultidimensionalPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.KloostermanPoisson

open Complex MultidimensionalPoisson CompleteCharacterSum
open scoped FourierTransform RealInnerProductSpace

/-- Residue vectors used by the finite Fourier coefficient. -/
def residueVector {d c : ℕ} (a : Fin d → Fin c) : Fin d → ZMod c :=
  fun i => ((a i).val : ZMod c)

/-- Integer frequency vectors reduced to the complete-sum modulus. -/
def frequencyVector {d c : ℕ} (m : Fin d → ℤ) : Fin d → ZMod c := fun i => (m i : ZMod c)

theorem finEquiv_apply (c : ℕ) [NeZero c] (a : Fin c) :
    ZMod.finEquiv c a = (a.val : ZMod c) := by
  cases c with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ c =>
    apply ZMod.val_injective
    change a.val = a.val % (c+1)
    exact (Nat.mod_eq_of_lt a.isLt).symm

def residueVectorEquiv (d c : ℕ) [NeZero c] :
    (Fin d → Fin c) ≃ (Fin d → ZMod c) :=
  Equiv.piCongrRight (fun _ => (ZMod.finEquiv c).toEquiv)

@[simp] theorem residueVectorEquiv_apply (d c : ℕ) [NeZero c] (a : Fin d → Fin c) :
    residueVectorEquiv d c a = residueVector a := by
  funext i
  exact finEquiv_apply c (a i)

/-- The residue vector agrees with reduction of every integer, including negative ones. -/
theorem residueVector_residues (d c : ℕ) [NeZero c] (n : Fin d → ℤ) :
    residueVector (residues d c n) = frequencyVector n := by
  let p := residueEquiv d c n
  have he := (residueEquiv d c).symm_apply_apply n
  change (residueEquiv d c).symm p = n at he
  funext i
  have hi := congrFun he i
  rw [residueEquiv_symm_apply] at hi
  change ((p.1 i).val : ZMod c) = (n i : ZMod c)
  rw [← hi]
  push_cast
  simp only [ZMod.natCast_self, mul_zero, zero_add]
  rfl

/-- Positive finite Fourier transform, matching Poisson synthesis. -/
def finiteFourier {d c : ℕ} [NeZero c] (A : (Fin d → ZMod c) → ℂ)
    (m : Fin d → ZMod c) : ℂ :=
  ∑ a : Fin d → ZMod c, A a * ZMod.stdAddChar (∑ i, m i * a i)

/-- The literal exponential in Euclidean Poisson is the standard additive character. -/
theorem residue_exp_eq (d c : ℕ) [NeZero c] (m : Fin d → ℤ) (a : Fin d → Fin c) :
    Complex.exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * ((a i).val : ℝ)) / (c : ℝ))) =
      ZMod.stdAddChar (∑ i, frequencyVector m i * residueVector a i) := by
  have he : (∑ i, frequencyVector (c := c) m i * residueVector a i) =
      ((∑ i, m i * ((a i).val : ℤ) : ℤ) : ZMod c) := by
    simp [frequencyVector, residueVector]
  rw [he, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem finite_residue_fourier (d c : ℕ) [NeZero c]
    (A : (Fin d → ZMod c) → ℂ) (m : Fin d → ℤ) :
    (∑ a : Fin d → Fin c, A (residueVector a) *
      Complex.exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * ((a i).val : ℝ)) / (c : ℝ)))) =
      finiteFourier A (frequencyVector m) := by
  simp_rw [residue_exp_eq]
  exact Fintype.sum_equiv (residueVectorEquiv d c) _ _ (fun a => by
    simp only [residueVectorEquiv_apply])

/-- Actual Poisson for an arbitrary function on the finite residue-vector ring. -/
theorem periodic_poisson_zmod (d c : ℕ) [NeZero c]
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (A : (Fin d → ZMod c) → ℂ) :
    (∑' n : Fin d → ℤ, A (frequencyVector n) * f (latticePoint d 1 n)) =
      ((c : ℂ) ^ d)⁻¹ * ∑' m : Fin d → ℤ,
        𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (latticePoint d (c : ℝ)⁻¹ m) *
          finiteFourier A (frequencyVector m) := by
  have h := periodic_poisson_exp d c f (fun a => A (residueVector a))
  simp_rw [finite_residue_fourier] at h
  simpa only [residueVector_residues, Complex.ofReal_pow, Complex.ofReal_natCast] using h

theorem summable_periodic_zmod (d c : ℕ) [NeZero c]
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (A : (Fin d → ZMod c) → ℂ) :
    Summable (fun n : Fin d → ℤ => A (frequencyVector n) * f (latticePoint d 1 n)) := by
  simpa only [residueVector_residues] using summable_periodic d c f (fun a => A (residueVector a))

theorem summable_fourier_zmod (d c : ℕ) [NeZero c]
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (A : (Fin d → ZMod c) → ℂ) :
    Summable (fun m : Fin d → ℤ =>
      𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (latticePoint d (c : ℝ)⁻¹ m) *
        finiteFourier A (frequencyVector m)) := by
  have h := summable_scaled_finite_dual d f (c := (c : ℝ))
    (by exact_mod_cast NeZero.pos c) (fun a => A (residueVector a)) (residuePoint d c)
  simpa only [residue_phase_eq_exp, finite_residue_fourier] using h

/-- The actual character-twisted Kloosterman sum at fixed modulus q*r. -/
def twistedKloosterman {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (a b : ZMod (q*r)) : ℂ :=
  ∑ y : (ZMod (q*r))ˣ, χ (toModulus q r (y : ZMod (q*r))) ^ 2 *
    ZMod.stdAddChar (a * (y : ZMod (q*r)) + b * (↑(y⁻¹) : ZMod (q*r)))

/-- Positive Kloosterman argument with exactly the multiplicative coefficients in Annals4.16. -/
def weightPlus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (x : Fin 3 → ZMod (q*r)) : ℂ :=
  χ (toModulus q r (x 0)) * starRingEnd ℂ (χ (toModulus q r (x 1 * x 2))) *
    twistedKloosterman χ (x 0) (x 1 * x 2)

/-- Negative first Kloosterman argument, keeping the original multiplicative coefficient. -/
def weightMinus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (x : Fin 3 → ZMod (q*r)) : ℂ :=
  χ (toModulus q r (x 0)) * starRingEnd ℂ (χ (toModulus q r (x 1 * x 2))) *
    twistedKloosterman χ (-x 0) (x 1 * x 2)

/-- Coordinates of a triple, with no multiplicities in the finite sum. -/
def tripleEquiv (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun x := (x 0, x 1, x 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨x,y,z⟩; rfl

theorem sum_triple {α : Type*} [Fintype α] (F : (Fin 3 → α) → ℂ) :
    ∑ x, F x = ∑ x₀, ∑ x₁, ∑ x₂, F ![x₀,x₁,x₂] := by
  rw [← (tripleEquiv α).symm.sum_comp F]
  simp only [Fintype.sum_prod_type, tripleEquiv, Equiv.coe_fn_symm_mk]

/-- Expanding the genuine finite Kloosterman Fourier coefficient gives exactly the numerator of G. -/
theorem finite_fourier_weightPlus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m : Fin 3 → ZMod (q*r)) :
    finiteFourier (weightPlus (r := r) χ) m =
      ∑ y : (ZMod (q*r))ˣ, ∑ x₀ : ZMod (q*r), ∑ x₁ : ZMod (q*r), ∑ x₂ : ZMod (q*r),
        χ (toModulus q r x₀) * starRingEnd ℂ (χ (toModulus q r (x₁*x₂))) *
          χ (toModulus q r (y : ZMod (q*r))) ^ 2 *
          ZMod.stdAddChar (m 0*x₀ + m 1*x₁ + m 2*x₂ + x₀*(y : ZMod (q*r)) +
            x₁*x₂*(↑(y⁻¹) : ZMod (q*r))) := by
  unfold finiteFourier weightPlus twistedKloosterman
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [sum_triple]
  apply Finset.sum_congr rfl
  intro x₀ _
  apply Finset.sum_congr rfl
  intro x₁ _
  apply Finset.sum_congr rfl
  intro x₂ _
  simp [Fin.sum_univ_succ, AddChar.map_add_eq_mul]
  ring

/-- Exact comparison with the independently defined normalized complete character sum. -/
theorem completeSum_eq_finiteFourier {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m : Fin 3 → ZMod (q*r)) :
    completeSum χ (m 0) (m 1) (m 2) =
      (((q*r : ℕ) : ℂ)^3)⁻¹ * finiteFourier (weightPlus (r := r) χ) m := by
  rw [finite_fourier_weightPlus]
  rfl

/-- The unnormalized finite Fourier coefficient is c³G, with c=q*r. -/
theorem finiteFourier_eq_completeSum {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m : Fin 3 → ZMod (q*r)) :
    finiteFourier (weightPlus (r := r) χ) m =
      (((q*r : ℕ) : ℂ)^3) * completeSum χ (m 0) (m 1) (m 2) := by
  rw [completeSum_eq_finiteFourier, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact pow_ne_zero _ (by exact_mod_cast NeZero.ne (q*r))

/-- Reflection of the first coordinate only. -/
def reflectFirst {α : Type*} [Neg α] (x : Fin 3 → α) : Fin 3 → α := ![-x 0,x 1,x 2]

def reflectFirstEquiv (α : Type*) [InvolutiveNeg α] : (Fin 3 → α) ≃ (Fin 3 → α) where
  toFun := reflectFirst
  invFun := reflectFirst
  left_inv x := by ext i; fin_cases i <;> simp [reflectFirst]
  right_inv x := by ext i; fin_cases i <;> simp [reflectFirst]

/-- The sign coefficient follows from χ(-1)χ(-a)=χ(a), without any primitivity assumption. -/
theorem weightMinus_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (x : Fin 3 → ZMod (q*r)) :
    weightMinus (r := r) χ x = χ (-1) * weightPlus (r := r) χ (reflectFirst x) := by
  have h (a : ZMod q) : χ (-1) * χ (-a) = χ a := by
    rw [← map_mul]
    congr 1
    ring
  dsimp [weightMinus, weightPlus, reflectFirst]
  rw [map_neg (toModulus q r)]
  simp only [← mul_assoc, h]

/-- Reflecting the first residue reflects exactly the first Fourier frequency. -/
theorem finiteFourier_weightMinus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m : Fin 3 → ZMod (q*r)) :
    finiteFourier (weightMinus (r := r) χ) m = χ (-1) * finiteFourier (weightPlus (r := r) χ) (reflectFirst m) := by
  unfold finiteFourier
  simp_rw [weightMinus_eq, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  apply Fintype.sum_equiv (reflectFirstEquiv (ZMod (q*r)))
  intro x
  change weightPlus (r := r) χ (reflectFirst x) * _ = weightPlus (r := r) χ (reflectFirst x) * _
  congr 2
  simp [Fin.sum_univ_succ, reflectFirst, reflectFirstEquiv]

/-- The negative-argument coefficient is exactly c³χ(-1)G(-m₁,m₂,m₃). -/
theorem finiteFourier_minus_eq_completeSum {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m : Fin 3 → ZMod (q*r)) :
    finiteFourier (weightMinus (r := r) χ) m =
      (((q*r : ℕ) : ℂ)^3) * (χ (-1) * completeSum χ (-m 0) (m 1) (m 2)) := by
  rw [finiteFourier_weightMinus, finiteFourier_eq_completeSum]
  dsimp [reflectFirst]
  ring

/-- Normalize the finite Fourier coefficient inside the absolutely convergent Poisson series. -/
theorem periodic_poisson_normalized (d c : ℕ) [NeZero c]
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (A : (Fin d → ZMod c) → ℂ) :
    (∑' n : Fin d → ℤ, A (frequencyVector n) * f (latticePoint d 1 n)) =
      ∑' m : Fin d → ℤ, (((c : ℂ)^d)⁻¹ * finiteFourier A (frequencyVector m)) *
        𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (latticePoint d (c : ℝ)⁻¹ m) := by
  rw [periodic_poisson_zmod, ← tsum_mul_left]
  apply tsum_congr
  intro m
  ring

/-- Actual absolute summability after covolume normalization of the finite coefficient. -/
theorem summable_normalized_fourier (d c : ℕ) [NeZero c]
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (A : (Fin d → ZMod c) → ℂ) :
    Summable (fun m : Fin d → ℤ => (((c : ℂ)^d)⁻¹ * finiteFourier A (frequencyVector m)) *
      𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (latticePoint d (c : ℝ)⁻¹ m)) := by
  refine ((summable_fourier_zmod d c f A).mul_left (((c : ℂ)^d)⁻¹)).congr ?_
  intro m
  ring

/-- Normalized negative coefficient, including the exact character sign. -/
theorem normalized_minus_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (m : Fin 3 → ZMod (q*r)) :
    (((q*r : ℕ) : ℂ)^3)⁻¹ * finiteFourier (weightMinus (r := r) χ) m =
      χ (-1) * completeSum χ (-m 0) (m 1) (m 2) := by
  have h := completeSum_eq_finiteFourier χ (reflectFirst m)
  change completeSum χ (-m 0) (m 1) (m 2) = _ at h
  rw [finiteFourier_weightMinus, h]
  ring

/-- Fixed-modulus three-dimensional Poisson for the positive twisted Kloosterman argument. -/
theorem poisson_plus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    (∑' n : Fin 3 → ℤ, weightPlus (r := r) χ (frequencyVector n) * f (latticePoint 3 1 n)) =
      ∑' m : Fin 3 → ℤ, completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
        𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ) (latticePoint 3 ((q*r : ℕ) : ℝ)⁻¹ m) := by
  rw [periodic_poisson_normalized]
  apply tsum_congr
  intro m
  rw [← completeSum_eq_finiteFourier]
  rfl

/-- Fixed-modulus negative-argument Poisson, exactly the χ(-1)G(-m₁,m₂,m₃) in Annals4.16. -/
theorem poisson_minus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    (∑' n : Fin 3 → ℤ, weightMinus (r := r) χ (frequencyVector n) * f (latticePoint 3 1 n)) =
      ∑' m : Fin 3 → ℤ, (χ (-1) * completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
        𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ) (latticePoint 3 ((q*r : ℕ) : ℝ)⁻¹ m) := by
  rw [periodic_poisson_normalized]
  apply tsum_congr
  intro m
  rw [normalized_minus_eq]
  rfl

theorem summable_primal_plus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    Summable (fun n : Fin 3 → ℤ => weightPlus (r := r) χ (frequencyVector n) * f (latticePoint 3 1 n)) :=
  summable_periodic_zmod 3 (q*r) f (weightPlus (r := r) χ)

theorem summable_primal_minus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    Summable (fun n : Fin 3 → ℤ => weightMinus (r := r) χ (frequencyVector n) * f (latticePoint 3 1 n)) :=
  summable_periodic_zmod 3 (q*r) f (weightMinus (r := r) χ)

theorem summable_dual_plus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    Summable (fun m : Fin 3 → ℤ => completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2) *
      𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ) (latticePoint 3 ((q*r : ℕ) : ℝ)⁻¹ m)) := by
  have h := summable_normalized_fourier 3 (q*r) f (weightPlus (r := r) χ)
  simpa only [← completeSum_eq_finiteFourier, frequencyVector] using h

theorem summable_dual_minus {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    Summable (fun m : Fin 3 → ℤ => (χ (-1) * completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2)) *
      𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ) (latticePoint 3 ((q*r : ℕ) : ℝ)⁻¹ m)) := by
  have h := summable_normalized_fourier 3 (q*r) f (weightMinus (r := r) χ)
  simpa only [normalized_minus_eq, frequencyVector] using h

/-- The primal coefficient is the literal integer character-weighted Kloosterman sum. -/
theorem weightPlus_integer {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (n : Fin 3 → ℤ) :
    weightPlus (r := r) χ (frequencyVector n) =
      χ (n 0 : ZMod q) * starRingEnd ℂ (χ ((n 1 : ZMod q)*(n 2 : ZMod q))) *
        ∑ y : (ZMod (q*r))ˣ, χ (toModulus q r (y : ZMod (q*r))) ^ 2 *
          ZMod.stdAddChar ((n 0 : ZMod (q*r)) * (y : ZMod (q*r)) +
            (n 1 : ZMod (q*r)) * (n 2 : ZMod (q*r)) * (↑(y⁻¹) : ZMod (q*r))) := by
  simp only [weightPlus, frequencyVector, map_intCast, map_mul, twistedKloosterman]

/-- The negative version changes only the first Kloosterman argument. -/
theorem weightMinus_integer {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (n : Fin 3 → ℤ) :
    weightMinus (r := r) χ (frequencyVector n) =
      χ (n 0 : ZMod q) * starRingEnd ℂ (χ ((n 1 : ZMod q)*(n 2 : ZMod q))) *
        ∑ y : (ZMod (q*r))ˣ, χ (toModulus q r (y : ZMod (q*r))) ^ 2 *
          ZMod.stdAddChar (-(n 0 : ZMod (q*r)) * (y : ZMod (q*r)) +
            (n 1 : ZMod (q*r)) * (n 2 : ZMod (q*r)) * (↑(y⁻¹) : ZMod (q*r))) := by
  simp only [weightMinus, frequencyVector, map_intCast, map_mul, twistedKloosterman]

end DirichletWeylBound.KloostermanPoisson
