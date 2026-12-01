module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumH
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumEvaluation
public import LeanEval.DirichletWeyl.WeylBoundDraft.RootNumber
public import Mathlib.RingTheory.LocalRing.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CompleteCharacterSumTrivial

open Complex CompleteCharacterSumH CompleteCharacterSumEvaluation CompleteCharacterSumFourier

/-- The Ramanujan sum over the actual unit group, with positive additive phase. -/
def ramanujan {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q))

theorem ramanujan_eq_sum {q : ℕ} [NeZero q] (a : ZMod q) :
    ramanujan a = ∑ x : ZMod q, (1 : DirichletCharacter ℂ q) x * ZMod.stdAddChar (a * x) := by
  rw [← sum_units_eq_sum (fun x : ZMod q =>
    (1 : DirichletCharacter ℂ q) x * ZMod.stdAddChar (a * x))]
  · simp only [MulChar.one_apply_coe, one_mul, ramanujan]
  · intro x hx
    rw [MulChar.map_nonunit _ hx, zero_mul]

theorem ramanujan_mul_unit {q : ℕ} [NeZero q] (a : ZMod q) (u : (ZMod q)ˣ) :
    ramanujan (a * (u : ZMod q)) = ramanujan a := by
  have hs := Equiv.sum_comp (Equiv.mulLeft u)
    (fun v : (ZMod q)ˣ => ZMod.stdAddChar (a * (v : ZMod q)))
  simpa only [ramanujan, Equiv.coe_mulLeft, Units.val_mul, mul_assoc] using hs

theorem ramanujan_mul_of_isUnit {q : ℕ} [NeZero q] (a b : ZMod q) (hb : IsUnit b) :
    ramanujan (a * b) = ramanujan a := by
  obtain ⟨u, rfl⟩ := hb
  exact ramanujan_mul_unit a u

theorem ramanujan_neg {q : ℕ} [NeZero q] (a : ZMod q) : ramanujan (-a) = ramanujan a := by
  simpa only [Units.val_neg, Units.val_one, mul_neg, mul_one] using ramanujan_mul_unit a (-1)

theorem character_mul_inverse {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    χ x * χ⁻¹ x = (1 : DirichletCharacter ℂ q) x := by
  rw [← MulChar.mul_apply, mul_inv_cancel]

theorem primitive_gauss_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) : gaussSum χ ZMod.stdAddChar ≠ 0 := by
  intro hz
  have hg := gaussSum_mul_star_eq_modulus χ hχ
  rw [hz, zero_mul] at hg
  exact (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℂ) ≠ 0) hg.symm

/-- A translated primitive character has the expected exact positive Fourier transform. -/
theorem primitive_shifted_fourier {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (a b : ZMod q) :
    (∑ t : ZMod q, χ (t + b) * ZMod.stdAddChar (a * t)) =
      gaussSum χ ZMod.stdAddChar * χ⁻¹ a * ZMod.stdAddChar (-a * b) := by
  rw [← Equiv.sum_comp (Equiv.addRight (-b))]
  simp only [Equiv.coe_addRight, neg_add_cancel_right]
  calc
    _ = (∑ t : ZMod q, χ t * ZMod.stdAddChar (a * t)) * ZMod.stdAddChar (-a * b) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      rw [show a * (t + -b) = a * t + -a * b by ring, AddChar.map_add_eq_mul]
      ring
    _ = _ := by rw [primitive_positive_fourier χ hχ]

/-- Primitive affine correlation with one slope normalized to one; the other slope may be a nonunit. -/
theorem primitive_affine_correlation_normalized {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (b c d : ZMod q) :
    (∑ t : ZMod q, χ (t + b) * χ⁻¹ (c * t + d)) = χ⁻¹ c * ramanujan (d - c * b) := by
  apply mul_left_cancel₀ (primitive_gauss_ne_zero χ hχ)
  rw [Finset.mul_sum]
  calc
    _ = ∑ t : ZMod q, χ (t + b) *
        ∑ x : ZMod q, χ x * ZMod.stdAddChar ((c * t + d) * x) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [primitive_positive_fourier χ hχ]
      ring
    _ = ∑ x : ZMod q, χ x * ZMod.stdAddChar (d * x) *
        ∑ t : ZMod q, χ (t + b) * ZMod.stdAddChar ((c * x) * t) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro t ht
      rw [show (c * t + d) * x = d * x + (c * x) * t by ring, AddChar.map_add_eq_mul]
      ring
    _ = ∑ x : ZMod q,
        gaussSum χ ZMod.stdAddChar * χ⁻¹ c *
          ((1 : DirichletCharacter ℂ q) x * ZMod.stdAddChar ((d - c * b) * x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [primitive_shifted_fourier χ hχ]
      simp only [map_mul]
      rw [← character_mul_inverse χ x]
      rw [show (d - c * b) * x = d * x + -(c * x) * b by ring, AddChar.map_add_eq_mul]
      ring
    _ = _ := by rw [← Finset.mul_sum, ← ramanujan_eq_sum]; ring

/-- The trivial auxiliary character in the exact H Fourier expansion gives the Ramanujan weight. -/
theorem Hhat_one_eq_ramanujan_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (m₁ m₂ m₃ : ZMod q) (r : ℕ) :
    Hhat 1 χ m₁ m₂ m₃ r = ∑ t : ZMod q, ∑ u : ZMod q,
      (χ (t + m₂ * u) * χ⁻¹ ((r : ZMod q) * t + m₁ * m₂) *
        χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u)) * ramanujan (m₃ * t) := by
  rw [Hhat_eq_triple_sum]
  simp only [inv_one]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro u hu
  rw [ramanujan_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [show m₃ * v * t = m₃ * t * v by ring]
  ring

/-- The t-row occurring in the unweighted part of H has an exact primitive correlation. -/
theorem affine_row_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m₁ m₂ u : ZMod q) (r : ℕ) :
    (∑ t : ZMod q, χ (t + m₂ * u) * χ⁻¹ ((r : ZMod q) * t + m₁ * m₂) *
      χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u)) =
      χ⁻¹ (r : ZMod q) * ramanujan m₂ * χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u) := by
  by_cases hu : IsUnit (-m₁ + (r : ZMod q) * u)
  · rw [← Finset.sum_mul, ← Finset.sum_mul, primitive_affine_correlation_normalized χ hχ]
    have harg : m₁ * m₂ - (r : ZMod q) * (m₂ * u) = m₂ * -(-m₁ + (r : ZMod q) * u) := by ring
    rw [harg, ramanujan_mul_of_isUnit _ _ hu.neg]
  · simp only [χ.map_nonunit hu, mul_zero, Finset.sum_const_zero]

/-- The unweighted double-character part is exactly the first term of Lemma 6.5. -/
theorem affine_double_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m₁ m₂ : ZMod q) (r : ℕ) :
    (∑ t : ZMod q, ∑ u : ZMod q,
      χ (t + m₂ * u) * χ⁻¹ ((r : ZMod q) * t + m₁ * m₂) *
        χ⁻¹ u * χ (-m₁ + (r : ZMod q) * u)) =
      (1 : DirichletCharacter ℂ q) (r : ZMod q) * ramanujan m₁ * ramanujan m₂ := by
  have hi : χ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  rw [Finset.sum_comm]
  simp_rw [affine_row_sum χ hχ]
  calc
    _ = χ⁻¹ (r : ZMod q) * ramanujan m₂ *
        ∑ u : ZMod q, χ⁻¹ (u + 0) * (χ⁻¹)⁻¹ ((r : ZMod q) * u + -m₁) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      simp only [inv_inv, add_zero]
      rw [add_comm ((r : ZMod q) * u)]
      ring
    _ = _ := by
      rw [primitive_affine_correlation_normalized χ⁻¹ hi]
      simp only [inv_inv, mul_zero, sub_zero, ramanujan_neg]
      calc
        _ = (χ (r : ZMod q) * χ⁻¹ (r : ZMod q)) * ramanujan m₁ * ramanujan m₂ := by ring
        _ = _ := by rw [character_mul_inverse]

/-- A primitive character against the Ramanujan difference gives the exact correction factor. -/
theorem ramanujan_difference_character_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) (m : ZMod q) :
    (∑ t : ZMod q, χ (t + 1) * (ramanujan (m * t) - ramanujan m)) =
      (q : ℂ) * (1 : DirichletCharacter ℂ q) m := by
  have hi : χ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  have hz : (∑ t : ZMod q, χ (t + 1)) = 0 := by
    calc
      _ = ∑ t : ZMod q, χ t := Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun t => χ t)
      _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ1
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  simp_rw [ramanujan_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v : ZMod q, (1 : DirichletCharacter ℂ q) v *
        ∑ t : ZMod q, χ (t + 1) * ZMod.stdAddChar ((m * v) * t) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [show m * t * v = m * v * t by ring]
      ring
    _ = gaussSum χ ZMod.stdAddChar * χ⁻¹ m *
        ∑ v : ZMod q, χ⁻¹ v * ZMod.stdAddChar ((-m) * v) := by
      simp_rw [primitive_shifted_fourier χ hχ]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      simp only [mul_one, map_mul, neg_mul]
      have hone : (1 : DirichletCharacter ℂ q) v * χ⁻¹ v = χ⁻¹ v := by
        rw [← MulChar.mul_apply, one_mul]
      calc
        _ = gaussSum χ ZMod.stdAddChar * χ⁻¹ m *
            ((1 : DirichletCharacter ℂ q) v * χ⁻¹ v) * ZMod.stdAddChar (-(m * v)) := by ring
        _ = _ := by rw [hone]; ring
    _ = _ := by
      rw [primitive_positive_fourier χ⁻¹ hi, inv_inv]
      have hneg : χ (-m) = χ (-1) * χ m := by rw [← map_mul]; congr 1; ring
      rw [hneg]
      calc
        _ = (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) *
            χ (-1) * (χ m * χ⁻¹ m) := by ring
        _ = _ := by
          rw [gaussSum_mul_inverse χ hχ, character_mul_inverse]
          have hs : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
          rw [mul_assoc (q : ℂ) (χ (-1)) (χ (-1)), hs, mul_one]

/-- Reduction modulo p detects units modulo every positive power of p. -/
theorem primePower_isUnit_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (x : ZMod (p ^ k)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (ne_of_gt hk)) (ZMod p) x ≠ 0 := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hx : ZMod.castHom (dvd_pow_self p (ne_of_gt hk)) (ZMod p) x = (x.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast _ _
  rw [hx, ne_eq, ZMod.natCast_eq_zero_iff]
  have hi := ZMod.isUnit_natCast_iff_not_dvd_pow (a := x.val) (d := k) hp hk
  simpa only [ZMod.natCast_zmod_val] using hi

/-- Prime-power residue rings are local; constructed from the actual residue reduction. -/
theorem primePower_isLocalRing {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : IsLocalRing (ZMod (p ^ k)) := by
  let : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt (ne_of_gt hk)⟩
  apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
  intro a b hab
  by_cases ha : IsUnit a
  · exact Or.inl ha
  · right
    by_contra hb
    rw [primePower_isUnit_iff hp hk] at ha hb hab
    have hza : ZMod.castHom (dvd_pow_self p (ne_of_gt hk)) (ZMod p) a = 0 := not_ne_iff.mp ha
    have hzb : ZMod.castHom (dvd_pow_self p (ne_of_gt hk)) (ZMod p) b = 0 := not_ne_iff.mp hb
    exact hab (by rw [map_add, hza, hzb, add_zero])

/-- In a local ring, adding a nonunit to a unit leaves a unit. -/
theorem isUnit_add_of_nonunit {q : ℕ} [IsLocalRing (ZMod q)]
    {a b : ZMod q} (ha : ¬ IsUnit a) (hb : IsUnit b) : IsUnit (a + b) := by
  by_contra h
  have hn : ¬ IsUnit (-a) := fun hn => ha (by simpa only [neg_neg] using hn.neg)
  have hsum : ¬ IsUnit (-a + (a + b)) := IsLocalRing.nonunits_add hn h
  apply hsum
  simpa only [neg_add_cancel_left] using hb

/-- A nonunit scalar times any residue remains a nonunit. -/
theorem nonunit_mul {q : ℕ} {a b : ZMod q} (ha : ¬ IsUnit a) : ¬ IsUnit (a * b) :=
  fun h => ha (IsUnit.mul_iff.mp h).1

/-- Inverting the unit variable in the correction term reduces it to primitive affine correlation. -/
theorem unit_inverse_correlation {q : ℕ} [NeZero q] [IsLocalRing (ZMod q)]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (r t : ZMod q) (ht : ¬ IsUnit t) :
    (∑ u : (ZMod q)ˣ, χ (1 - r * (u : ZMod q)) * χ⁻¹ (1 + r * (u : ZMod q) * t)) =
      ramanujan r := by
  rw [← Equiv.sum_comp (Equiv.inv (ZMod q)ˣ)]
  calc
    _ = ∑ u : (ZMod q)ˣ, χ ((u : ZMod q) - r) * χ⁻¹ ((u : ZMod q) + r * t) := by
      apply Finset.sum_congr rfl
      intro u hu
      change χ (1 - r * (↑(u⁻¹) : ZMod q)) * χ⁻¹ (1 + r * (↑(u⁻¹) : ZMod q) * t) = _
      have he₁ : 1 - r * (↑(u⁻¹) : ZMod q) = (↑(u⁻¹) : ZMod q) * ((u : ZMod q) - r) := by
        rw [mul_sub, u.inv_mul]
        ring
      have he₂ : 1 + r * (↑(u⁻¹) : ZMod q) * t = (↑(u⁻¹) : ZMod q) * ((u : ZMod q) + r * t) := by
        rw [mul_add, u.inv_mul]
        ring
      rw [he₁, he₂]
      simp only [map_mul]
      have hc : χ (↑(u⁻¹) : ZMod q) * χ⁻¹ (↑(u⁻¹) : ZMod q) = 1 := by
        rw [character_mul_inverse, MulChar.one_apply_coe]
      calc
        _ = (χ (↑(u⁻¹) : ZMod q) * χ⁻¹ (↑(u⁻¹) : ZMod q)) *
            (χ ((u : ZMod q) - r) * χ⁻¹ ((u : ZMod q) + r * t)) := by ring
        _ = _ := by rw [hc, one_mul]
    _ = ∑ u : ZMod q, χ (u + -r) * χ⁻¹ (1 * u + r * t) := by
      simp only [one_mul, ← sub_eq_add_neg]
      apply sum_units_eq_sum (fun u : ZMod q => χ (u - r) * χ⁻¹ (u + r * t))
      intro u hu
      have hrt : ¬ IsUnit (r * t) := fun h => ht (IsUnit.mul_iff.mp h).2
      rw [(χ⁻¹).map_nonunit (IsLocalRing.nonunits_add hu hrt), mul_zero]
    _ = _ := by
      rw [primitive_affine_correlation_normalized χ hχ]
      simp only [map_one, one_mul, sub_neg_eq_add]
      rw [show r * t + r = r * (t + 1) by ring]
      exact ramanujan_mul_of_isUnit r (t + 1) (isUnit_add_of_nonunit ht isUnit_one)

/-- The four-character affine kernel from the exact H Fourier expansion. -/
def affineKernel {q : ℕ} (χ : DirichletCharacter ℂ q) (m₁ m₂ r t u : ZMod q) : ℂ :=
  χ (t + m₂ * u) * χ⁻¹ (r * t + m₁ * m₂) * χ⁻¹ u * χ (-m₁ + r * u)

/-- The correction term with an arbitrary unit-invariant weight. -/
def weightedAffineSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m₁ m₂ r : ZMod q) (W : ZMod q → ℂ) : ℂ :=
  ∑ t : ZMod q, ∑ u : ZMod q, affineKernel χ m₁ m₂ r t u * W t

theorem weightedAffineSum_eq_units {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (m₁ m₂ r : ZMod q) (W : ZMod q → ℂ) :
    weightedAffineSum χ m₁ m₂ r W =
      ∑ u : (ZMod q)ˣ, ∑ t : ZMod q, affineKernel χ m₁ m₂ r t (u : ZMod q) * W t := by
  unfold weightedAffineSum
  rw [Finset.sum_comm]
  symm
  apply sum_units_eq_sum (fun u : ZMod q => ∑ t : ZMod q, affineKernel χ m₁ m₂ r t u * W t)
  intro u hu
  simp only [affineKernel, (χ⁻¹).map_nonunit hu, mul_zero, zero_mul, Finset.sum_const_zero]

/-- The unit rescaling in the normalized correction term is an exact kernel identity. -/
theorem affineKernel_unit_scale {q : ℕ} (χ : DirichletCharacter ℂ q)
    (r t : ZMod q) (u : (ZMod q)ˣ) :
    affineKernel χ 1 1 r ((u : ZMod q) * t) (u : ZMod q) =
      χ (-1) * χ (t + 1) *
        (χ (1 - r * (u : ZMod q)) * χ⁻¹ (1 + r * (u : ZMod q) * t)) := by
  unfold affineKernel
  simp only [one_mul, mul_one]
  rw [show (u : ZMod q) * t + (u : ZMod q) = (u : ZMod q) * (t + 1) by ring,
    show -1 + r * (u : ZMod q) = (-1) * (1 - r * (u : ZMod q)) by ring]
  simp only [map_mul]
  have hc : χ (u : ZMod q) * χ⁻¹ (u : ZMod q) = 1 := by
    rw [character_mul_inverse, MulChar.one_apply_coe]
  rw [show r * ((u : ZMod q) * t) + 1 = 1 + r * (u : ZMod q) * t by ring]
  calc
    _ = (χ (u : ZMod q) * χ⁻¹ (u : ZMod q)) *
        (χ (-1) * χ (t + 1) * (χ (1 - r * (u : ZMod q)) * χ⁻¹ (1 + r * (u : ZMod q) * t))) := by ring
    _ = _ := by rw [hc, one_mul]

/-- The normalized correction, evaluated by the unit inverse correlation. -/
theorem weightedAffineSum_one {q : ℕ} [NeZero q] [IsLocalRing (ZMod q)]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (r : ZMod q)
    (W : ZMod q → ℂ) (hW : ∀ t, IsUnit t → W t = 0)
    (hWu : ∀ (u : (ZMod q)ˣ) t, W ((u : ZMod q) * t) = W t) :
    weightedAffineSum χ 1 1 r W = χ (-1) * ramanujan r * ∑ t : ZMod q, χ (t + 1) * W t := by
  rw [weightedAffineSum_eq_units]
  calc
    _ = ∑ u : (ZMod q)ˣ, ∑ t : ZMod q,
        (χ (-1) * χ (t + 1) *
          (χ (1 - r * (u : ZMod q)) * χ⁻¹ (1 + r * (u : ZMod q) * t))) * W t := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Equiv.sum_comp (Units.mulLeft u)]
      simp only [Units.mulLeft_apply, hWu, affineKernel_unit_scale]
    _ = ∑ t : ZMod q, χ (-1) * χ (t + 1) * W t *
        ∑ u : (ZMod q)ˣ, χ (1 - r * (u : ZMod q)) * χ⁻¹ (1 + r * (u : ZMod q) * t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hu : IsUnit t
      · rw [hW t hu]; ring
      · rw [unit_inverse_correlation χ hχ r t hu]; ring

/-- Unit scaling normalizes the first two frequencies in the affine kernel. -/
theorem affineKernel_scale_frequencies {q : ℕ} (χ : DirichletCharacter ℂ q)
    (r t u : ZMod q) (a b : (ZMod q)ˣ) :
    affineKernel χ (a : ZMod q) (b : ZMod q) r
      ((a : ZMod q) * (b : ZMod q) * t) ((a : ZMod q) * u) = affineKernel χ 1 1 r t u := by
  unfold affineKernel
  have h₁ : (a : ZMod q) * (b : ZMod q) * t + (b : ZMod q) * ((a : ZMod q) * u) =
      (a : ZMod q) * (b : ZMod q) * (t + u) := by ring
  have h₂ : r * ((a : ZMod q) * (b : ZMod q) * t) + (a : ZMod q) * (b : ZMod q) =
      (a : ZMod q) * (b : ZMod q) * (r * t + 1) := by ring
  have h₃ : -(a : ZMod q) + r * ((a : ZMod q) * u) =
      (a : ZMod q) * (-1 + r * u) := by ring
  rw [h₁, h₂, h₃]
  simp only [map_mul, one_mul, mul_one]
  rw [MulChar.inv_apply_eq_inv' χ (a : ZMod q), MulChar.inv_apply_eq_inv' χ (b : ZMod q)]
  have ha : χ (a : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr a.isUnit
  have hb : χ (b : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr b.isUnit
  field_simp

theorem weightedAffineSum_scale_frequencies {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (r : ZMod q) (a b : (ZMod q)ˣ)
    (W : ZMod q → ℂ) (hWu : ∀ (v : (ZMod q)ˣ) t, W ((v : ZMod q) * t) = W t) :
    weightedAffineSum χ (a : ZMod q) (b : ZMod q) r W = weightedAffineSum χ 1 1 r W := by
  unfold weightedAffineSum
  rw [← Equiv.sum_comp (Units.mulLeft (a * b))]
  simp only [Units.mulLeft_apply, Units.val_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Equiv.sum_comp (Units.mulLeft a)]
  simp only [Units.mulLeft_apply, affineKernel_scale_frequencies]
  have hw := hWu (a * b) t
  simp only [Units.val_mul] at hw
  rw [hw]

/-- The complete nonunit correction is supported precisely on unit first and second frequencies. -/
theorem weightedAffineSum_eq {q : ℕ} [NeZero q] [IsLocalRing (ZMod q)]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m₁ m₂ r : ZMod q)
    (W : ZMod q → ℂ) (hW : ∀ t, IsUnit t → W t = 0)
    (hWu : ∀ (u : (ZMod q)ˣ) t, W ((u : ZMod q) * t) = W t) :
    weightedAffineSum χ m₁ m₂ r W =
      (1 : DirichletCharacter ℂ q) (m₁ * m₂) * χ (-1) * ramanujan r *
        ∑ t : ZMod q, χ (t + 1) * W t := by
  by_cases hm : IsUnit (m₁ * m₂)
  · obtain ⟨a, ha⟩ := (IsUnit.mul_iff.mp hm).1
    obtain ⟨b, hb⟩ := (IsUnit.mul_iff.mp hm).2
    rw [MulChar.one_apply hm, one_mul, ← ha, ← hb,
      weightedAffineSum_scale_frequencies χ r a b W hWu]
    exact weightedAffineSum_one χ hχ r W hW hWu
  · rw [MulChar.map_nonunit _ hm, zero_mul, zero_mul, zero_mul]
    unfold weightedAffineSum
    apply Finset.sum_eq_zero
    intro t ht
    apply Finset.sum_eq_zero
    intro u hu
    by_cases htunit : IsUnit t
    · rw [hW t htunit, mul_zero]
    · have hrt : ¬ IsUnit (r * t) := fun h => htunit (IsUnit.mul_iff.mp h).2
      simp only [affineKernel, (χ⁻¹).map_nonunit (IsLocalRing.nonunits_add hrt hm), mul_zero, zero_mul]

/-- The exact trivial Fourier coefficient over a local residue ring. -/
theorem Hhat_trivial_local {q : ℕ} [NeZero q] [IsLocalRing (ZMod q)]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) :
    Hhat 1 χ m₁ m₂ m₃ r =
      (1 : DirichletCharacter ℂ q) (r : ZMod q) * ramanujan m₁ * ramanujan m₂ * ramanujan m₃ +
      (q : ℂ) * ramanujan (r : ZMod q) * χ (-1) * (1 : DirichletCharacter ℂ q) (m₁ * m₂ * m₃) := by
  let W : ZMod q → ℂ := fun t => ramanujan (m₃ * t) - ramanujan m₃
  have hW : ∀ t, IsUnit t → W t = 0 := by
    intro t ht
    dsimp [W]
    rw [ramanujan_mul_of_isUnit m₃ t ht, sub_self]
  have hWu : ∀ (u : (ZMod q)ˣ) t, W ((u : ZMod q) * t) = W t := by
    intro u t
    dsimp [W]
    rw [show m₃ * ((u : ZMod q) * t) = (m₃ * t) * (u : ZMod q) by ring,
      ramanujan_mul_unit]
  have hs : Hhat 1 χ m₁ m₂ m₃ r =
      (∑ t : ZMod q, ∑ u : ZMod q, affineKernel χ m₁ m₂ (r : ZMod q) t u) * ramanujan m₃ +
        weightedAffineSum χ m₁ m₂ (r : ZMod q) W := by
    rw [Hhat_one_eq_ramanujan_sum]
    unfold weightedAffineSum
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro u hu
    dsimp [affineKernel, W]
    ring
  rw [hs, weightedAffineSum_eq χ hχ m₁ m₂ (r : ZMod q) W hW hWu]
  change (∑ t : ZMod q, ∑ u : ZMod q, _) * _ + _ = _
  rw [show (∑ t : ZMod q, ∑ u : ZMod q, affineKernel χ m₁ m₂ (r : ZMod q) t u) =
      (1 : DirichletCharacter ℂ q) (r : ZMod q) * ramanujan m₁ * ramanujan m₂ from
    affine_double_sum χ hχ m₁ m₂ r]
  change _ + (1 : DirichletCharacter ℂ q) (m₁ * m₂) * χ (-1) * ramanujan (r : ZMod q) *
      (∑ t : ZMod q, χ (t + 1) * (ramanujan (m₃ * t) - ramanujan m₃)) = _
  rw [ramanujan_difference_character_sum χ hχ hχ1 m₃]
  simp only [map_mul]
  ring

/-- Annals Lemma 6.5 for every prime power, with arbitrary residue frequencies. -/
theorem Hhat_trivial_primePower {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (m₁ m₂ m₃ : ZMod (p ^ k)) (r : ℕ) :
    Hhat 1 χ m₁ m₂ m₃ r =
      (1 : DirichletCharacter ℂ (p ^ k)) (r : ZMod (p ^ k)) * ramanujan m₁ * ramanujan m₂ * ramanujan m₃ +
      (p ^ k : ℕ) * ramanujan (r : ZMod (p ^ k)) * χ (-1) *
        (1 : DirichletCharacter ℂ (p ^ k)) (m₁ * m₂ * m₃) := by
  let : IsLocalRing (ZMod (p ^ k)) := primePower_isLocalRing (Fact.out : p.Prime) hk
  have hχ1 : χ ≠ 1 := by
    intro he
    have hc := hχ
    rw [DirichletCharacter.isPrimitive_def, he, DirichletCharacter.conductor_one] at hc
    exact (ne_of_gt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (ne_of_gt hk))) hc.symm
  exact Hhat_trivial_local χ hχ hχ1 m₁ m₂ m₃ r

/-- Full affine correlation when the first slope is a unit; the second may be a nonunit. -/
theorem primitive_affine_correlation_left_unit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (a b c d : ZMod q) (ha : IsUnit a) :
    (∑ t : ZMod q, χ (a * t + b) * χ⁻¹ (c * t + d)) =
      χ a * χ⁻¹ c * ramanujan (a * d - b * c) := by
  obtain ⟨u, rfl⟩ := ha
  have he : (u : ZMod q) * (↑(u⁻¹) : ZMod q) = 1 := u.mul_inv
  calc
    _ = χ (u : ZMod q) * ∑ t : ZMod q,
        χ (t + (↑(u⁻¹) : ZMod q) * b) * χ⁻¹ (c * t + d) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have ht' : (u : ZMod q) * t + b = (u : ZMod q) * (t + (↑(u⁻¹) : ZMod q) * b) := by
        rw [mul_add, ← mul_assoc, he, one_mul]
      rw [ht']
      simp only [map_mul, mul_assoc]
    _ = _ := by
      rw [primitive_affine_correlation_normalized χ hχ]
      have hr : ramanujan (d - c * ((↑(u⁻¹) : ZMod q) * b)) = ramanujan ((u : ZMod q) * d - b * c) := by
        rw [← ramanujan_mul_unit (d - c * ((↑(u⁻¹) : ZMod q) * b)) u]
        congr 1
        calc
          _ = (u : ZMod q) * d - b * c * ((u : ZMod q) * (↑(u⁻¹) : ZMod q)) := by ring
          _ = _ := by rw [he, mul_one]
      rw [hr]
      ring

/-- Primitive affine correlation under the correct common-coprimality condition in a local residue ring. -/
theorem primitive_affine_correlation {q : ℕ} [NeZero q] [IsLocalRing (ZMod q)]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (a b c d : ZMod q) (hac : IsCoprime a c) :
    (∑ t : ZMod q, χ (a * t + b) * χ⁻¹ (c * t + d)) =
      χ a * χ⁻¹ c * ramanujan (a * d - b * c) := by
  have hunit : IsUnit a ∨ IsUnit c := by
    obtain ⟨x, y, hxy⟩ := hac
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hxy with h | h
    · exact Or.inl (IsUnit.mul_iff.mp h).2
    · exact Or.inr (IsUnit.mul_iff.mp h).2
  rcases hunit with ha | hc
  · exact primitive_affine_correlation_left_unit χ hχ a b c d ha
  · have hi : χ⁻¹.IsPrimitive := by
      rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
        ← DirichletCharacter.isPrimitive_def]
    calc
      _ = ∑ t : ZMod q, χ⁻¹ (c * t + d) * (χ⁻¹)⁻¹ (a * t + b) := by
        simp only [inv_inv, mul_comm]
      _ = χ⁻¹ c * χ a * ramanujan (c * b - d * a) := by
        simpa only [inv_inv] using primitive_affine_correlation_left_unit χ⁻¹ hi c d a b hc
      _ = _ := by
        rw [show c * b - d * a = -(a * d - b * c) by ring, ramanujan_neg]
        ring

/-- Lemma 6.3 for prime powers; IsCoprime in ZMod is the Bezout form of gcd(a,c,p^k)=1. -/
theorem primitive_affine_correlation_primePower {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (a b c d : ZMod (p ^ k)) (hac : IsCoprime a c) :
    (∑ t : ZMod (p ^ k), χ (a * t + b) * χ⁻¹ (c * t + d)) =
      χ a * χ⁻¹ c * ramanujan (a * d - b * c) := by
  let : IsLocalRing (ZMod (p ^ k)) := primePower_isLocalRing (Fact.out : p.Prime) hk
  exact primitive_affine_correlation χ hχ a b c d hac

end DirichletWeylBound.CompleteCharacterSumTrivial
