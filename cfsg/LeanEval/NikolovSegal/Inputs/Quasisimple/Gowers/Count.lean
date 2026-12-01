module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Gowers.Conv

/-!
# Gowers.Count

Real-valued convolution `cv` on a finite group, the iterated convolution `hseq`, and the
`ℓ²`-estimate for quasirandom groups (Gowers' trick, Nikolov–Segal, Annals 2007, §2).
-/

public section

namespace NikolovSegal.KeyThm.Gowers

open Finset

variable {G : Type*} [Group G] [Fintype G]

/-- Convolution of real functions: `cv u v x = ∑ z, u (x z⁻¹) v z`. -/
@[expose] noncomputable def cv (u v : G → ℝ) (x : G) : ℝ := ∑ z, u (x * z⁻¹) * v z

theorem cv_l2 (m : ℕ) (hq : IsQuasirandom G m) (u v : G → ℝ) (hu : ∑ z, u z = 0) :
    (m : ℝ) * ∑ x, (cv u v x) ^ 2 ≤ Fintype.card G * (∑ z, u z ^ 2) * ∑ z, v z ^ 2 := by
  classical
  have h := conv_l2_bound m hq (fun z => (u z : ℂ)) (by exact_mod_cast hu)
    (WithLp.toLp 2 (fun z => (v z : ℂ)))
  have e1 : ∀ x, (convOp (fun z => (u z : ℂ)) (WithLp.toLp 2 (fun z => (v z : ℂ)))).ofLp x
      = ((cv u v x : ℝ) : ℂ) := by
    intro x
    rw [convOp_apply]
    simp [cv]
  rw [norm_sq_eq_sum, norm_sq_eq_sum (WithLp.toLp 2 (fun z => (v z : ℂ)))] at h
  simp only [e1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  simpa using h

theorem sum_cv (u v : G → ℝ) : ∑ x, cv u v x = (∑ z, u z) * ∑ z, v z := by
  unfold cv
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ x, u (x * z⁻¹) = ∑ x, u x := Fintype.sum_equiv (Equiv.mulRight z⁻¹) _ _ fun x => rfl
  rw [this]

theorem cv_sub_const (u v : G → ℝ) (c : ℝ) (x : G) :
    cv (fun y => u y - c) v x = cv u v x - c * ∑ z, v z := by
  unfold cv
  simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

variable (a : ℕ → G → ℝ)

/-- `hseq a k = a 0 ⋆ ⋯ ⋆ a k`. -/
@[expose] noncomputable def hseq : ℕ → G → ℝ
  | 0 => a 0
  | k + 1 => cv (hseq k) (a (k + 1))

/-- `s k = ∑ a k`, `P k = ∏_{i ≤ k} s i`. -/
@[expose] noncomputable def sz (k : ℕ) : ℝ := ∑ x, a k x
@[expose] noncomputable def Pr (k : ℕ) : ℝ := ∏ i ∈ range (k + 1), sz a i

theorem sum_hseq (k : ℕ) : ∑ x, hseq a k x = Pr a k := by
  induction k with
  | zero => simp [hseq, Pr, sz]
  | succ k ih => rw [hseq, sum_cv, ih]; simp only [Pr,
                   sz]; rw [prod_range_succ (fun i => ∑ x, a i x) (k+1)]

/-- Deviation energy. -/
@[expose] noncomputable def Dv (k : ℕ) : ℝ := ∑ x, (hseq a k x - Pr a k / Fintype.card G) ^ 2

variable {a}

theorem dv_zero (ha : ∀ i x, a i x = 0 ∨ a i x = 1) : Dv a 0 ≤ Pr a 0 := by
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsq : ∀ x, a 0 x ^ 2 = a 0 x := fun x => by rcases ha 0 x with h | h <;> simp [h]
  have hs : 0 ≤ sz a 0 := Finset.sum_nonneg fun x _ => by rcases ha 0 x with h | h <;> simp [h]
  have hP : Pr a 0 = sz a 0 := by simp [Pr]
  rw [Dv, hP]
  simp only [hseq]
  set c := sz a 0 / Fintype.card G with hc
  have : ∑ x, (a 0 x - c) ^ 2 = sz a 0 - c * sz a 0 := by
    have e : ∀ x, (a 0 x - c) ^ 2 = a 0 x - 2 * c * a 0 x + c ^ 2 := fun x => by
      rw [sub_sq, hsq]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [sz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card G : ℝ) * c = ∑ x, a 0 x := by
      rw [hc]; field_simp; rfl
    have h2 : (Fintype.card G : ℝ) * c ^ 2 = c * ∑ x, a 0 x := by rw [← this]; ring
    linarith
  rw [this]
  have : 0 ≤ c * sz a 0 := mul_nonneg (div_nonneg hs hcard.le) hs
  linarith

theorem sz_nonneg (ha : ∀ i x, a i x = 0 ∨ a i x = 1) (k : ℕ) : 0 ≤ sz a k :=
  Finset.sum_nonneg fun x _ => by rcases ha k x with h | h <;> simp [h]

theorem sum_sq_a (ha : ∀ i x, a i x = 0 ∨ a i x = 1) (k : ℕ) : ∑ x, a k x ^ 2 = sz a k :=
  Finset.sum_congr rfl fun x _ => by rcases ha k x with h | h <;> simp [h]

theorem Pr_succ (k : ℕ) : Pr a (k + 1) = Pr a k * sz a (k + 1) := by
  simp only [Pr]; exact prod_range_succ _ _

theorem hseq_succ_sub (k : ℕ) (x : G) :
    hseq a (k + 1) x - Pr a (k + 1) / Fintype.card G =
      cv (fun y => hseq a k y - Pr a k / Fintype.card G) (a (k + 1)) x := by
  rw [cv_sub_const, Pr_succ]
  simp only [hseq, sz]
  ring

theorem dv_succ (m : ℕ) (hq : IsQuasirandom G m) (ha : ∀ i x, a i x = 0 ∨ a i x = 1) (k : ℕ) :
    (m : ℝ) * Dv a (k + 1) ≤ Fintype.card G * Dv a k * sz a (k + 1) := by
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hu : ∑ y, (hseq a k y - Pr a k / Fintype.card G) = 0 := by
    rw [Finset.sum_sub_distrib, sum_hseq]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have := cv_l2 m hq _ (a (k + 1)) hu
  rw [sum_sq_a ha] at this
  simp only [Dv, hseq_succ_sub]
  exact this

theorem dv_bound (m : ℕ) (hq : IsQuasirandom G m) (ha : ∀ i x, a i x = 0 ∨ a i x = 1) (k : ℕ) :
    (m : ℝ) ^ k * Dv a k ≤ (Fintype.card G : ℝ) ^ k * Pr a k := by
  induction k with
  | zero => simpa using dv_zero ha
  | succ k ih =>
    have h1 := dv_succ m hq ha k
    have hm : (0 : ℝ) ≤ (m : ℝ) ^ k := by positivity
    have hs := sz_nonneg ha (k + 1)
    calc (m : ℝ) ^ (k + 1) * Dv a (k + 1) = (m : ℝ) ^ k * ((m : ℝ) * Dv a (k + 1)) := by ring
      _ ≤ (m : ℝ) ^ k * (Fintype.card G * Dv a k * sz a (k + 1)) := by gcongr
      _ = Fintype.card G * ((m : ℝ) ^ k * Dv a k) * sz a (k + 1) := by ring
      _ ≤ Fintype.card G * ((Fintype.card G : ℝ) ^ k * Pr a k) * sz a (k + 1) := by gcongr
      _ = (Fintype.card G : ℝ) ^ (k + 1) * Pr a (k + 1) := by rw [Pr_succ]; ring

theorem dev_sq_le (ha : ∀ i x, a i x = 0 ∨ a i x = 1) (k : ℕ) (g : G) :
    (hseq a (k + 1) g - Pr a (k + 1) / Fintype.card G) ^ 2 ≤ Dv a k * sz a (k + 1) := by
  rw [hseq_succ_sub]
  unfold cv
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun z => hseq a k (g * z⁻¹) - Pr a k / Fintype.card G) (a (k + 1))
  rw [sum_sq_a ha] at h
  have e : ∑ z, (hseq a k (g * z⁻¹) - Pr a k / Fintype.card G) ^ 2 = Dv a k :=
    Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g)) _ _ fun z => rfl
  rw [e] at h
  exact h

end NikolovSegal.KeyThm.Gowers
