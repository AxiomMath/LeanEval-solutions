module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterCRT
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumTrivial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CompleteCharacterSumCRT

open Complex CharacterCRT CompleteCharacterSumH CompleteCharacterSumFourier CompleteCharacterSumTrivial

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The cross modulus is a unit in the first CRT factor. -/
def leftCrossUnit (h : m.Coprime n) : (ZMod m)ˣ := ZMod.unitOfCoprime n h.symm

/-- The cross modulus is a unit in the second CRT factor. -/
def rightCrossUnit (h : m.Coprime n) : (ZMod n)ˣ := ZMod.unitOfCoprime m h

omit [NeZero m] [NeZero n] in
@[simp] theorem leftCrossUnit_coe (h : m.Coprime n) : (leftCrossUnit h : ZMod m) = n :=
  ZMod.coe_unitOfCoprime n h.symm

omit [NeZero m] [NeZero n] in
@[simp] theorem rightCrossUnit_coe (h : m.Coprime n) : (rightCrossUnit h : ZMod n) = m :=
  ZMod.coe_unitOfCoprime m h

/-- Additive characters commute with inflation by the complementary modulus. -/
theorem stdAddChar_inflate_left (a : ℤ) :
    ZMod.stdAddChar ((n : ZMod (m * n)) * (a : ZMod (m * n))) = ZMod.stdAddChar (a : ZMod m) := by
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

theorem stdAddChar_inflate_right (a : ℤ) :
    ZMod.stdAddChar ((m : ZMod (m * n)) * (a : ZMod (m * n))) = ZMod.stdAddChar (a : ZMod n) := by
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

/-- The additive character on the first CRT summand has the inverse cross-modulus scale. -/
theorem stdAddChar_crt_left (h : m.Coprime n) (x : ZMod m) :
    ZMod.stdAddChar ((ZMod.chineseRemainder h).symm (x, 0)) =
      ZMod.stdAddChar ((↑((leftCrossUnit h)⁻¹) : ZMod m) * x) := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective ((↑((leftCrossUnit h)⁻¹) : ZMod m) * x)
  have he : (ZMod.chineseRemainder h).symm (x, 0) = (n : ZMod (m * n)) * (a : ZMod (m * n)) := by
    apply (ZMod.chineseRemainder h).injective
    rw [RingEquiv.apply_symm_apply, map_mul, map_natCast, map_intCast]
    apply Prod.ext
    · change x = (n : ZMod m) * (a : ZMod m)
      rw [ha, ← leftCrossUnit_coe h, ← mul_assoc, (leftCrossUnit h).mul_inv, one_mul]
    · change (0 : ZMod n) = (n : ZMod n) * (a : ZMod n)
      rw [ZMod.natCast_self, zero_mul]
  rw [he, stdAddChar_inflate_left, ha]

/-- The additive character on the second CRT summand has the inverse cross-modulus scale. -/
theorem stdAddChar_crt_right (h : m.Coprime n) (y : ZMod n) :
    ZMod.stdAddChar ((ZMod.chineseRemainder h).symm (0, y)) =
      ZMod.stdAddChar ((↑((rightCrossUnit h)⁻¹) : ZMod n) * y) := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective ((↑((rightCrossUnit h)⁻¹) : ZMod n) * y)
  have he : (ZMod.chineseRemainder h).symm (0, y) = (m : ZMod (m * n)) * (a : ZMod (m * n)) := by
    apply (ZMod.chineseRemainder h).injective
    rw [RingEquiv.apply_symm_apply, map_mul, map_natCast, map_intCast]
    apply Prod.ext
    · change (0 : ZMod m) = (m : ZMod m) * (a : ZMod m)
      rw [ZMod.natCast_self, zero_mul]
    · change y = (m : ZMod n) * (a : ZMod n)
      rw [ha, ← rightCrossUnit_coe h, ← mul_assoc, (rightCrossUnit h).mul_inv, one_mul]
  rw [he, stdAddChar_inflate_right, ha]

/-- Exact additive CRT factorization, including both inverse cross-modulus scales. -/
theorem stdAddChar_crt (h : m.Coprime n) (z : ZMod (m * n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((↑((leftCrossUnit h)⁻¹) : ZMod m) * (ZMod.chineseRemainder h z).1) *
      ZMod.stdAddChar ((↑((rightCrossUnit h)⁻¹) : ZMod n) * (ZMod.chineseRemainder h z).2) := by
  have hz : z = (ZMod.chineseRemainder h).symm ((ZMod.chineseRemainder h z).1, 0) +
      (ZMod.chineseRemainder h).symm (0, (ZMod.chineseRemainder h z).2) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, RingEquiv.symm_apply_apply]
  calc
    _ = ZMod.stdAddChar ((ZMod.chineseRemainder h).symm ((ZMod.chineseRemainder h z).1, 0)) *
        ZMod.stdAddChar ((ZMod.chineseRemainder h).symm (0, (ZMod.chineseRemainder h z).2)) := by
      rw [← AddChar.map_add_eq_mul, ← hz]
    _ = _ := by rw [stdAddChar_crt_left, stdAddChar_crt_right]

omit [NeZero m] [NeZero n] in
/-- The constructed character factors split inverse values as well. -/
theorem inverse_factorization (h : m.Coprime n) (χ : DirichletCharacter ℂ (m * n)) (z : ZMod (m * n)) :
    χ⁻¹ z = (leftFactor (ZMod.chineseRemainder h) χ)⁻¹ (ZMod.chineseRemainder h z).1 *
      (rightFactor (ZMod.chineseRemainder h) χ)⁻¹ (ZMod.chineseRemainder h z).2 := by
  rw [MulChar.inv_apply_eq_inv', factorization (ZMod.chineseRemainder h) χ,
    mul_inv, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv']

/-- Multiplicative separation of a finite sum under the actual CRT bijection. -/
theorem sum_crt_mul (h : m.Coprime n) (F : ZMod m → ℂ) (G : ZMod n → ℂ) :
    (∑ x : ZMod (m * n), F (ZMod.chineseRemainder h x).1 * G (ZMod.chineseRemainder h x).2) =
      (∑ a : ZMod m, F a) * (∑ b : ZMod n, G b) := by
  let e := (ZMod.chineseRemainder h).toEquiv
  change (∑ x : ZMod (m * n), F (e x).1 * G (e x).2) = _
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Three finite residue sums split as the product of the corresponding local triple sums. -/
theorem triple_sum_crt_mul (h : m.Coprime n)
    (F : ZMod m → ZMod m → ZMod m → ℂ) (G : ZMod n → ZMod n → ZMod n → ℂ) :
    (∑ t : ZMod (m * n), ∑ u : ZMod (m * n), ∑ v : ZMod (m * n),
      F (ZMod.chineseRemainder h t).1 (ZMod.chineseRemainder h u).1 (ZMod.chineseRemainder h v).1 *
      G (ZMod.chineseRemainder h t).2 (ZMod.chineseRemainder h u).2 (ZMod.chineseRemainder h v).2) =
      (∑ t : ZMod m, ∑ u : ZMod m, ∑ v : ZMod m, F t u v) *
        (∑ t : ZMod n, ∑ u : ZMod n, ∑ v : ZMod n, G t u v) := by
  have hv (t u : ZMod (m * n)) := sum_crt_mul h
    (F (ZMod.chineseRemainder h t).1 (ZMod.chineseRemainder h u).1)
    (G (ZMod.chineseRemainder h t).2 (ZMod.chineseRemainder h u).2)
  simp_rw [hv]
  have hu (t : ZMod (m * n)) := sum_crt_mul h
    (fun u => ∑ v : ZMod m, F (ZMod.chineseRemainder h t).1 u v)
    (fun u => ∑ v : ZMod n, G (ZMod.chineseRemainder h t).2 u v)
  simp_rw [hu]
  exact sum_crt_mul h (fun t => ∑ u : ZMod m, ∑ v : ZMod m, F t u v)
    (fun t => ∑ u : ZMod n, ∑ v : ZMod n, G t u v)

/-- One summand in the actual affine Hhat expansion. -/
def summand {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ r t u v : ZMod q) : ℂ :=
  affineKernel χ m₁ m₂ r t u * ZMod.stdAddChar (m₃ * v * t) * ψ⁻¹ v

theorem Hhat_eq_sum_summand {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) :
    Hhat ψ χ m₁ m₂ m₃ r = ∑ t : ZMod q, ∑ u : ZMod q, ∑ v : ZMod q,
      summand ψ χ m₁ m₂ m₃ (r : ZMod q) t u v := by
  exact Hhat_eq_triple_sum ψ χ m₁ m₂ m₃ r

/-- Exact CRT factorization of each actual triple-sum summand. -/
theorem summand_factorization (h : m.Coprime n) (ψ χ : DirichletCharacter ℂ (m * n))
    (m₁ m₂ m₃ r t u v : ZMod (m * n)) :
    summand ψ χ m₁ m₂ m₃ r t u v =
      summand (leftFactor (ZMod.chineseRemainder h) ψ) (leftFactor (ZMod.chineseRemainder h) χ)
        (ZMod.chineseRemainder h m₁).1 (ZMod.chineseRemainder h m₂).1
        ((ZMod.chineseRemainder h m₃).1 * (↑((leftCrossUnit h)⁻¹) : ZMod m))
        (ZMod.chineseRemainder h r).1 (ZMod.chineseRemainder h t).1
        (ZMod.chineseRemainder h u).1 (ZMod.chineseRemainder h v).1 *
      summand (rightFactor (ZMod.chineseRemainder h) ψ) (rightFactor (ZMod.chineseRemainder h) χ)
        (ZMod.chineseRemainder h m₁).2 (ZMod.chineseRemainder h m₂).2
        ((ZMod.chineseRemainder h m₃).2 * (↑((rightCrossUnit h)⁻¹) : ZMod n))
        (ZMod.chineseRemainder h r).2 (ZMod.chineseRemainder h t).2
        (ZMod.chineseRemainder h u).2 (ZMod.chineseRemainder h v).2 := by
  unfold summand affineKernel
  rw [factorization (ZMod.chineseRemainder h) χ, inverse_factorization h χ,
    inverse_factorization h χ, factorization (ZMod.chineseRemainder h) χ,
    inverse_factorization h ψ, stdAddChar_crt h]
  simp only [map_add, map_mul, map_neg, Prod.fst_add, Prod.snd_add, Prod.fst_mul,
    Prod.snd_mul, Prod.fst_neg, Prod.snd_neg]
  rw [show (↑((leftCrossUnit h)⁻¹) : ZMod m) *
      ((ZMod.chineseRemainder h m₃).1 * (ZMod.chineseRemainder h v).1 * (ZMod.chineseRemainder h t).1) =
      ((ZMod.chineseRemainder h m₃).1 * (↑((leftCrossUnit h)⁻¹) : ZMod m)) *
        (ZMod.chineseRemainder h v).1 * (ZMod.chineseRemainder h t).1 by ring,
    show (↑((rightCrossUnit h)⁻¹) : ZMod n) *
      ((ZMod.chineseRemainder h m₃).2 * (ZMod.chineseRemainder h v).2 * (ZMod.chineseRemainder h t).2) =
      ((ZMod.chineseRemainder h m₃).2 * (↑((rightCrossUnit h)⁻¹) : ZMod n)) *
        (ZMod.chineseRemainder h v).2 * (ZMod.chineseRemainder h t).2 by ring]
  ring

/-- Genuine CRT product of Hhat, retaining the inverse additive scales in the third frequencies. -/
theorem Hhat_crt_scaled (h : m.Coprime n) (ψ χ : DirichletCharacter ℂ (m * n))
    (m₁ m₂ m₃ : ZMod (m * n)) (r : ℕ) :
    Hhat ψ χ m₁ m₂ m₃ r =
      Hhat (leftFactor (ZMod.chineseRemainder h) ψ) (leftFactor (ZMod.chineseRemainder h) χ)
        (ZMod.chineseRemainder h m₁).1 (ZMod.chineseRemainder h m₂).1
        ((ZMod.chineseRemainder h m₃).1 * (↑((leftCrossUnit h)⁻¹) : ZMod m)) r *
      Hhat (rightFactor (ZMod.chineseRemainder h) ψ) (rightFactor (ZMod.chineseRemainder h) χ)
        (ZMod.chineseRemainder h m₁).2 (ZMod.chineseRemainder h m₂).2
        ((ZMod.chineseRemainder h m₃).2 * (↑((rightCrossUnit h)⁻¹) : ZMod n)) r := by
  simp_rw [Hhat_eq_sum_summand]
  simp_rw [summand_factorization h ψ χ]
  simp only [map_natCast, Prod.fst_natCast, Prod.snd_natCast]
  exact triple_sum_crt_mul h _ _

/-- A unit multiplier in the third frequency contributes exactly the auxiliary character value, without primitivity. -/
theorem Hhat_mul_unit {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r : ℕ) (a : (ZMod q)ˣ) :
    Hhat ψ χ m₁ m₂ (m₃ * (a : ZMod q)) r = ψ (a : ZMod q) * Hhat ψ χ m₁ m₂ m₃ r := by
  unfold Hhat multiplicativeFourier
  rw [← Equiv.sum_comp (Units.mulLeft a⁻¹)]
  simp only [Units.mulLeft_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have he : (m₃ * (a : ZMod q)) * ((↑(a⁻¹) : ZMod q) * v) = m₃ * v := by
    rw [mul_assoc m₃, ← mul_assoc (a : ZMod q), a.mul_inv, one_mul]
  have hi : ψ⁻¹ (↑(a⁻¹) : ZMod q) = ψ (a : ZMod q) := by
    rw [MulChar.inv_apply_eq_inv']
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, a.inv_mul, map_one]
  rw [he, map_mul ψ⁻¹, hi]
  ring

/-- The precise unimodular phase in CRT factorization of Hhat. -/
def crtPhase (h : m.Coprime n) (ψ : DirichletCharacter ℂ (m * n)) : ℂ :=
  leftFactor (ZMod.chineseRemainder h) ψ (↑((leftCrossUnit h)⁻¹) : ZMod m) *
    rightFactor (ZMod.chineseRemainder h) ψ (↑((rightCrossUnit h)⁻¹) : ZMod n)

omit [NeZero m] [NeZero n] in
theorem norm_crtPhase (h : m.Coprime n) (ψ : DirichletCharacter ℂ (m * n)) : ‖crtPhase h ψ‖ = 1 := by
  rw [crtPhase, norm_mul, DirichletCharacter.unit_norm_eq_one,
    DirichletCharacter.unit_norm_eq_one, one_mul]

/-- Exact CRT formula for arbitrary frequencies with the cross-modulus scales isolated as a phase. -/
theorem Hhat_crt (h : m.Coprime n) (ψ χ : DirichletCharacter ℂ (m * n))
    (m₁ m₂ m₃ : ZMod (m * n)) (r : ℕ) :
    Hhat ψ χ m₁ m₂ m₃ r = crtPhase h ψ *
      Hhat (leftFactor (ZMod.chineseRemainder h) ψ) (leftFactor (ZMod.chineseRemainder h) χ)
        (ZMod.chineseRemainder h m₁).1 (ZMod.chineseRemainder h m₂).1 (ZMod.chineseRemainder h m₃).1 r *
      Hhat (rightFactor (ZMod.chineseRemainder h) ψ) (rightFactor (ZMod.chineseRemainder h) χ)
        (ZMod.chineseRemainder h m₁).2 (ZMod.chineseRemainder h m₂).2 (ZMod.chineseRemainder h m₃).2 r := by
  rw [Hhat_crt_scaled h ψ χ m₁ m₂ m₃ r, Hhat_mul_unit, Hhat_mul_unit]
  unfold crtPhase
  ring

/-- The actual Hhat norm factors exactly over coprime moduli for arbitrary residue parameters. -/
theorem norm_Hhat_crt (h : m.Coprime n) (ψ χ : DirichletCharacter ℂ (m * n))
    (m₁ m₂ m₃ : ZMod (m * n)) (r : ℕ) :
    ‖Hhat ψ χ m₁ m₂ m₃ r‖ =
      ‖Hhat (leftFactor (ZMod.chineseRemainder h) ψ) (leftFactor (ZMod.chineseRemainder h) χ)
        (ZMod.chineseRemainder h m₁).1 (ZMod.chineseRemainder h m₂).1 (ZMod.chineseRemainder h m₃).1 r‖ *
      ‖Hhat (rightFactor (ZMod.chineseRemainder h) ψ) (rightFactor (ZMod.chineseRemainder h) χ)
        (ZMod.chineseRemainder h m₁).2 (ZMod.chineseRemainder h m₂).2 (ZMod.chineseRemainder h m₃).2 r‖ := by
  rw [Hhat_crt, norm_mul, norm_mul, norm_crtPhase, one_mul]

/-- Arbitrary local frequencies permit simultaneous unit rescaling of m1,m2 and r. -/
theorem affineKernel_rescale {q : ℕ} (χ : DirichletCharacter ℂ q)
    (m₁ m₂ r t u : ZMod q) (a b d : (ZMod q)ˣ) :
    affineKernel χ (m₁ * (a : ZMod q)) (m₂ * (b : ZMod q)) (r * (d : ZMod q))
      ((↑(a * b * d⁻¹) : ZMod q) * t) ((↑(a * d⁻¹) : ZMod q) * u) =
      affineKernel χ m₁ m₂ r t u := by
  have hd : (d : ZMod q) * (↑(d⁻¹) : ZMod q) = 1 := d.mul_inv
  unfold affineKernel
  simp only [Units.val_mul]
  have h₁ : (a : ZMod q) * (b : ZMod q) * (↑(d⁻¹) : ZMod q) * t +
      (m₂ * (b : ZMod q)) * ((a : ZMod q) * (↑(d⁻¹) : ZMod q) * u) =
      (a : ZMod q) * (b : ZMod q) * (↑(d⁻¹) : ZMod q) * (t + m₂ * u) := by ring
  have h₂ : (r * (d : ZMod q)) * ((a : ZMod q) * (b : ZMod q) * (↑(d⁻¹) : ZMod q) * t) +
      (m₁ * (a : ZMod q)) * (m₂ * (b : ZMod q)) =
      (a : ZMod q) * (b : ZMod q) * (r * t + m₁ * m₂) := by
    calc
      _ = (a : ZMod q) * (b : ZMod q) * (r * ((d : ZMod q) * (↑(d⁻¹) : ZMod q)) * t + m₁ * m₂) := by ring
      _ = _ := by rw [hd, mul_one]
  have h₃ : -(m₁ * (a : ZMod q)) + (r * (d : ZMod q)) * ((a : ZMod q) * (↑(d⁻¹) : ZMod q) * u) =
      (a : ZMod q) * (-m₁ + r * u) := by
    calc
      _ = (a : ZMod q) * (-m₁ + r * ((d : ZMod q) * (↑(d⁻¹) : ZMod q)) * u) := by ring
      _ = _ := by rw [hd, mul_one]
  rw [h₁, h₂, h₃]
  simp only [map_mul]
  rw [MulChar.inv_apply_eq_inv' χ (a : ZMod q), MulChar.inv_apply_eq_inv' χ (b : ZMod q),
    MulChar.inv_apply_eq_inv' χ (↑(d⁻¹) : ZMod q)]
  have ha : χ (a : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr a.isUnit
  have hb : χ (b : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr b.isUnit
  have hdχ : χ (↑(d⁻¹) : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr d⁻¹.isUnit
  field_simp

/-- General unit rescaling of the actual H sum, with no support or primitivity assumptions. -/
theorem H_rescale {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r r' : ℕ) (a b c d : (ZMod q)ˣ)
    (hr : (r' : ZMod q) = (r : ZMod q) * (d : ZMod q)) :
    H χ (m₁ * (a : ZMod q)) (m₂ * (b : ZMod q)) (m₃ * (c : ZMod q)) r' =
      H χ m₁ m₂ (m₃ * (↑(a * b * c * d⁻¹) : ZMod q)) r := by
  rw [H_eq_affine_sum, H_eq_affine_sum]
  change (∑ u : ZMod q, ∑ t : ZMod q, affineKernel χ (m₁ * (a : ZMod q)) (m₂ * (b : ZMod q))
    (r' : ZMod q) t u * ZMod.stdAddChar ((m₃ * (c : ZMod q)) * t)) =
    ∑ u : ZMod q, ∑ t : ZMod q, affineKernel χ m₁ m₂ (r : ZMod q) t u *
      ZMod.stdAddChar ((m₃ * (↑(a * b * c * d⁻¹) : ZMod q)) * t)
  rw [hr, ← Equiv.sum_comp (Units.mulLeft (a * d⁻¹))]
  simp only [Units.mulLeft_apply]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Equiv.sum_comp (Units.mulLeft (a * b * d⁻¹))]
  simp only [Units.mulLeft_apply, affineKernel_rescale]
  apply Finset.sum_congr rfl
  intro t ht
  congr 2
  simp only [Units.val_mul]
  ring

/-- Exact character factor for simultaneous unit rescaling, valid also on nonunit frequencies. -/
theorem Hhat_rescale {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r r' : ℕ) (a b c d : (ZMod q)ˣ)
    (hr : (r' : ZMod q) = (r : ZMod q) * (d : ZMod q)) :
    Hhat ψ χ (m₁ * (a : ZMod q)) (m₂ * (b : ZMod q)) (m₃ * (c : ZMod q)) r' =
      ψ (↑(a * b * c * d⁻¹) : ZMod q) * Hhat ψ χ m₁ m₂ m₃ r := by
  have he : Hhat ψ χ (m₁ * (a : ZMod q)) (m₂ * (b : ZMod q)) (m₃ * (c : ZMod q)) r' =
      Hhat ψ χ m₁ m₂ (m₃ * (↑(a * b * c * d⁻¹) : ZMod q)) r := by
    unfold Hhat multiplicativeFourier
    apply Finset.sum_congr rfl
    intro v hv
    dsimp only
    rw [show (m₃ * (c : ZMod q)) * v = (m₃ * v) * (c : ZMod q) by ring,
      H_rescale χ m₁ m₂ (m₃ * v) r r' a b c d hr]
    rw [show (m₃ * v) * (↑(a * b * c * d⁻¹) : ZMod q) =
      (m₃ * (↑(a * b * c * d⁻¹) : ZMod q)) * v by ring]
  rw [he, Hhat_mul_unit]

/-- General unit rescaling leaves the actual Hhat norm unchanged. -/
theorem norm_Hhat_rescale {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ : ZMod q) (r r' : ℕ) (a b c d : (ZMod q)ˣ)
    (hr : (r' : ZMod q) = (r : ZMod q) * (d : ZMod q)) :
    ‖Hhat ψ χ (m₁ * (a : ZMod q)) (m₂ * (b : ZMod q)) (m₃ * (c : ZMod q)) r'‖ =
      ‖Hhat ψ χ m₁ m₂ m₃ r‖ := by
  rw [Hhat_rescale ψ χ m₁ m₂ m₃ r r' a b c d hr, norm_mul,
    DirichletCharacter.unit_norm_eq_one, one_mul]

/-- Natural unit factors can be removed from arbitrary base parameters, with their exact auxiliary phase. -/
theorem Hhat_nat_rescale {q : ℕ} [NeZero q] (ψ χ : DirichletCharacter ℂ q)
    (m₁ m₂ m₃ r A B C D : ℕ) (hA : A.Coprime q) (hB : B.Coprime q)
    (hC : C.Coprime q) (hD : D.Coprime q) :
    Hhat ψ χ (m₁ * A) (m₂ * B) (m₃ * C) (r * D) =
      ψ (↑(ZMod.unitOfCoprime A hA * ZMod.unitOfCoprime B hB *
        ZMod.unitOfCoprime C hC * (ZMod.unitOfCoprime D hD)⁻¹) : ZMod q) *
      Hhat ψ χ m₁ m₂ m₃ r := by
  have h := Hhat_rescale ψ χ m₁ m₂ m₃ r (r * D)
    (ZMod.unitOfCoprime A hA) (ZMod.unitOfCoprime B hB)
    (ZMod.unitOfCoprime C hC) (ZMod.unitOfCoprime D hD)
    (by simp only [Nat.cast_mul, ZMod.coe_unitOfCoprime])
  simpa only [Nat.cast_mul, ZMod.coe_unitOfCoprime] using h

/-- Prime-supported local parameters are isolated from arbitrary coprime factors, even when the local frequencies are nonunits. -/
theorem Hhat_primePower_isolate {p k : ℕ} [NeZero p]
    (ψ χ : DirichletCharacter ℂ (p ^ k)) (a b c d A B C D : ℕ)
    (hA : A.Coprime (p ^ k)) (hB : B.Coprime (p ^ k))
    (hC : C.Coprime (p ^ k)) (hD : D.Coprime (p ^ k)) :
    Hhat ψ χ (p ^ a * A) (p ^ b * B) (p ^ c * C) (p ^ d * D) =
      ψ (↑(ZMod.unitOfCoprime A hA * ZMod.unitOfCoprime B hB *
        ZMod.unitOfCoprime C hC * (ZMod.unitOfCoprime D hD)⁻¹) : ZMod (p ^ k)) *
      Hhat ψ χ (p ^ a) (p ^ b) (p ^ c) (p ^ d) := by
  simpa only [Nat.cast_pow, Nat.cast_mul] using
    Hhat_nat_rescale ψ χ (p ^ a) (p ^ b) (p ^ c) (p ^ d) A B C D hA hB hC hD

/-- The CRT norm formula in the natural frequency variables of the original complete sum. -/
theorem norm_Hhat_crt_nat (h : m.Coprime n) (ψ χ : DirichletCharacter ℂ (m * n))
    (m₁ m₂ m₃ r : ℕ) :
    ‖Hhat ψ χ m₁ m₂ m₃ r‖ =
      ‖Hhat (leftFactor (ZMod.chineseRemainder h) ψ) (leftFactor (ZMod.chineseRemainder h) χ) m₁ m₂ m₃ r‖ *
      ‖Hhat (rightFactor (ZMod.chineseRemainder h) ψ) (rightFactor (ZMod.chineseRemainder h) χ) m₁ m₂ m₃ r‖ := by
  simpa only [map_natCast, Prod.fst_natCast, Prod.snd_natCast] using norm_Hhat_crt h ψ χ m₁ m₂ m₃ r

end DirichletWeylBound.CompleteCharacterSumCRT
