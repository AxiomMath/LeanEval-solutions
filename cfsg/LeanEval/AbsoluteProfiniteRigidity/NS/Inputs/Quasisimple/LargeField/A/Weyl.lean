module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Basic

/-!
# Weyl elements of involutions in `SL_n`

For an involution `σ` of `Fin n` and units `c`, `Wsl σ c = X Y X` with
`X = 1 + N`, `Y = 1 - (c)⁻¹ E_{σ a, a}` is the monomial matrix with `c_a` at `(a, σ a)` and
`-c_a⁻¹` at `(σ a, a)` (for `a < σ a`), `1` on fixed points; it lies in `U₊ U₋ U₊`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `N = ∑_{a<σ a} p_a E_{a,σ a}`. -/
@[expose] def Nm (σ : Equiv.Perm (Fin n)) (p : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if a < σ a ∧ b = σ a then p a else 0

/-- `M = ∑_{a<σ a} q_a E_{σ a,a}`. -/
@[expose] def Mm (σ : Equiv.Perm (Fin n)) (q : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if b < σ b ∧ a = σ b then q b else 0

/-- Projector onto the `a < σ a` points. -/
@[expose] def Dl (σ : Equiv.Perm (Fin n)) (K : Type) [Field K] : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun a => if a < σ a then 1 else 0

/-- Projector onto the `σ a < a` points. -/
@[expose] def Dr (σ : Equiv.Perm (Fin n)) (K : Type) [Field K] : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun a => if σ a < a then 1 else 0

variable {σ : Equiv.Perm (Fin n)}

theorem Nm_mul_Nm (hσ : ∀ a, σ (σ a) = a) (p r : Fin n → K) : Nm σ p * Nm σ r = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  simp only [Nm, Matrix.of_apply]
  by_cases h1 : a < σ a ∧ c = σ a
  · by_cases h2 : c < σ c ∧ b = σ c
    · exfalso
      obtain ⟨h1a, h1b⟩ := h1
      obtain ⟨h2a, h2b⟩ := h2
      subst h1b
      rw [hσ] at h2a
      exact absurd h1a (not_lt.mpr h2a.le)
    · simp [h2]
  · simp [h1]

theorem Mm_mul_Mm (hσ : ∀ a, σ (σ a) = a) (p r : Fin n → K) : Mm σ p * Mm σ r = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  simp only [Mm, Matrix.of_apply]
  by_cases h1 : c < σ c ∧ a = σ c
  · by_cases h2 : b < σ b ∧ c = σ b
    · exfalso
      obtain ⟨h1a, h1b⟩ := h1
      obtain ⟨h2a, h2b⟩ := h2
      subst h2b
      rw [hσ] at h1a
      exact absurd h2a (not_lt.mpr h1a.le)
    · simp [h2]
  · simp [h1]

theorem Nm_mul_Mm (hσ : ∀ a, σ (σ a) = a) (p q : Fin n → K) (a b : Fin n) :
    (Nm σ p * Mm σ q) a b = if a = b ∧ a < σ a then p a * q a else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
  · simp only [Nm, Mm, Matrix.of_apply]
    by_cases h : a < σ a
    · by_cases hab : a = b
      · subst hab; simp [h, hσ]
      · have : ¬ (b < σ b ∧ σ a = σ b) := fun ⟨_, e⟩ => hab (by
          have := congrArg σ e; rw [hσ, hσ] at this; exact this)
        simp [h, this, hab]
    · simp [h]
  · intro c _ hc
    simp only [Nm, Matrix.of_apply]
    simp [hc]
  · simp

theorem Mm_mul_Nm (hσ : ∀ a, σ (σ a) = a) (p q : Fin n → K) (a b : Fin n) :
    (Mm σ q * Nm σ p) a b = if a = b ∧ σ a < a then q (σ a) * p (σ a) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
  · simp only [Nm, Mm, Matrix.of_apply]
    by_cases h : σ a < a
    · by_cases hab : a = b
      · subst hab; simp [h, hσ]
      · have : ¬ (σ a < σ (σ a) ∧ b = σ (σ a)) := fun ⟨_, e⟩ => hab (by rw [hσ] at e; exact e.symm)
        simp [h, hσ, hab]
        intro h'; exact absurd h'.symm hab
    · simp [h, hσ]
  · intro c _ hc
    simp only [Nm, Mm, Matrix.of_apply]
    by_cases h1 : c < σ c ∧ a = σ c
    · exfalso; apply hc; rw [h1.2, hσ]
    · simp [h1]
  · simp

theorem Nm_mul_Dr (hσ : ∀ a, σ (σ a) = a) (p : Fin n → K) : Nm σ p * Dr σ K = Nm σ p := by
  ext a b
  rw [Dr, Matrix.mul_diagonal]
  simp only [Nm, Matrix.of_apply]
  by_cases h : a < σ a ∧ b = σ a
  · obtain ⟨h1, h2⟩ := h
    subst h2
    simp [hσ, h1]
  · simp [h]

/-- Monomial matrices `monM w d`: entry `d b` at `(w b, b)`. -/
@[expose] def monM (w : Equiv.Perm (Fin n)) (d : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if a = w b then d b else 0

theorem monM_mul (w w' : Equiv.Perm (Fin n)) (d d' : Fin n → K) :
    monM w d * monM w' d' = monM (w * w') (fun b => d (w' b) * d' b) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (w' b)]
  · by_cases h : a = w (w' b) <;> simp [monM, h, Equiv.Perm.mul_apply]
  · intro c _ hc
    simp only [monM, Matrix.of_apply]
    rw [if_neg hc, mul_zero]
  · simp

/-- The Weyl matrix of an involution with parameters `c` (on the points `a < σ a`). -/
@[expose] def Wf (σ : Equiv.Perm (Fin n)) (c : Fin n → K) : Fin n → K := fun b =>
  if σ b = b then 1 else if b < σ b then -(c b)⁻¹ else c (σ b)

theorem one_add_Nm_Mm (hσ : ∀ a, σ (σ a) = a) (c : Fin n → K) (hc : ∀ a, c a ≠ 0) :
    (1 + Nm σ c) * (1 + Mm σ (fun a => -(c a)⁻¹)) * (1 + Nm σ c) = monM σ (Wf σ c) := by
  have hNM : ∀ a b, (Nm σ c * Mm σ (fun a => -(c a)⁻¹)) a b = - (Dl σ K) a b := by
    intro a b
    rw [Nm_mul_Mm hσ]
    simp only [Dl, Matrix.neg_apply, Matrix.diagonal_apply]
    by_cases h : a = b ∧ a < σ a
    · obtain ⟨h1, h2⟩ := h
      subst h1; simp [h2, hc]
    · by_cases hab : a = b
      · subst hab; simp_all; split_ifs <;> simp
      · simp [h, hab]
  have hMN : ∀ a b, (Mm σ (fun a => -(c a)⁻¹) * Nm σ c) a b = - (Dr σ K) a b := by
    intro a b
    rw [Mm_mul_Nm hσ]
    simp only [Dr, Matrix.neg_apply, Matrix.diagonal_apply]
    by_cases h : a = b ∧ σ a < a
    · obtain ⟨h1, h2⟩ := h
      subst h1; simp [h2, hc]
    · by_cases hab : a = b
      · subst hab; simp_all; split_ifs <;> simp
      · simp [h, hab]
  have e1 : (Nm σ c * Mm σ (fun a => -(c a)⁻¹)) = - Dl σ K := Matrix.ext hNM
  have e2 : (Mm σ (fun a => -(c a)⁻¹) * Nm σ c) = - Dr σ K := Matrix.ext hMN
  have e3 := Nm_mul_Nm hσ c c
  have e4 := Nm_mul_Dr hσ c
  have expand : (1 + Nm σ c) * (1 + Mm σ (fun a => -(c a)⁻¹)) * (1 + Nm σ c) =
      1 + 2 • Nm σ c + Mm σ (fun a => -(c a)⁻¹) + Nm σ c * Mm σ (fun a => -(c a)⁻¹) +
        Mm σ (fun a => -(c a)⁻¹) * Nm σ c + Nm σ c * (Mm σ (fun a => -(c a)⁻¹) * Nm σ c)
        + Nm σ c * Nm σ c := by noncomm_ring
  have e5 : Nm σ c * (-Dr σ K) = -Nm σ c := by rw [mul_neg, e4]
  rw [expand, e1, e2, e3, e5]
  ext a b
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Dl, Dr, Matrix.diagonal_apply,
    Nm, Mm, Matrix.of_apply, monM, Wf, Matrix.zero_apply, two_smul]
  rcases lt_trichotomy b (σ b) with hlt | heq | hgt
  · have h1 : ¬ (σ b = b) := ne_of_gt hlt
    simp only [h1, if_false, hlt, if_true]
    by_cases hab : a = b
    · subst hab
      have hna : ¬ σ a < a := not_lt.mpr hlt.le
      have hne : a ≠ σ a := ne_of_lt hlt
      simp [hlt, hna, hne]
    · have hN : ¬ (a < σ a ∧ b = σ a) := by
        rintro ⟨h1', h2'⟩
        have : a = σ b := by rw [h2', hσ]
        rw [this, hσ] at h1'
        exact absurd hlt (lt_asymm h1')
      simp [hab, hN]
  · have heq' : σ b = b := heq.symm
    simp only [heq', if_true]
    by_cases hab : a = b
    · subst hab
      simp [heq', lt_irrefl]
    · have hN : ¬ (a < σ a ∧ b = σ a) := by
        rintro ⟨h1', h2'⟩
        have : a = σ b := by rw [h2', hσ]
        rw [heq'] at this
        exact hab this
      have hM : ¬ (b < σ b) := by rw [heq']; exact lt_irrefl _
      simp [hab, hN, hM, Ne.symm hab]
  · have h1 : ¬ (σ b = b) := ne_of_lt hgt
    have h2 : ¬ (b < σ b) := not_lt.mpr hgt.le
    simp only [h1, h2, if_false]
    by_cases hab : a = b
    · subst hab
      have hna : ¬ a < σ a := not_lt.mpr hgt.le
      have hne : a ≠ σ a := ne_of_gt hgt
      simp [hna, hgt, hne]
    · have hiff : (a < σ a ∧ b = σ a) ↔ a = σ b := by
        constructor
        · rintro ⟨_, h2'⟩; rw [h2', hσ]
        · intro h; subst h; rw [hσ]; exact ⟨hgt, rfl⟩
      simp only [hiff]
      by_cases hs : a = σ b
      · subst hs; simp [hab]
      · simp [hab, hs]

theorem Nm_apply_self (p : Fin n → K) (a : Fin n) : Nm σ p a a = 0 := by
  simp only [Nm, Matrix.of_apply]
  split_ifs with h
  · exact absurd h.2 (ne_of_lt h.1)
  · rfl

theorem Mm_apply_self (q : Fin n → K) (a : Fin n) : Mm σ q a a = 0 := by
  simp only [Mm, Matrix.of_apply]
  split_ifs with h
  · exact absurd h.2 (ne_of_lt h.1)
  · rfl

theorem det_one_add_Nm (p : Fin n → K) : (1 + Nm σ p).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · simp [Nm_apply_self]
  · intro a b hba
    simp only [Matrix.add_apply, Matrix.one_apply, Nm, Matrix.of_apply]
    have h1 : a ≠ b := ne_of_gt hba
    rw [if_neg h1, if_neg]
    · simp
    · rintro ⟨h2, h3⟩
      exact absurd hba (not_lt.mpr (by rw [h3]; exact h2.le))

theorem det_one_add_Mm (q : Fin n → K) : (1 + Mm σ q).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [Mm_apply_self]
  · intro a b hab
    simp only [Matrix.add_apply, Matrix.one_apply, Mm, Matrix.of_apply]
    have h1 : a ≠ b := ne_of_lt hab
    rw [if_neg h1, if_neg]
    · simp
    · rintro ⟨h2, h3⟩
      exact absurd hab (not_lt.mpr (by rw [h3]; exact h2.le))

/-- `1 + N` as an element of `SL_n`. -/
@[expose] def Xsl (σ : Equiv.Perm (Fin n)) (p : Fin n → K) : SL n K :=
  ⟨1 + Nm σ p, det_one_add_Nm p⟩

/-- `1 + M` as an element of `SL_n`. -/
@[expose] def Ysl (σ : Equiv.Perm (Fin n)) (q : Fin n → K) : SL n K :=
  ⟨1 + Mm σ q, det_one_add_Mm q⟩

theorem Xsl_mem (p : Fin n → K) : Xsl σ p ∈ Uplus n K := by
  intro a b hab
  have hab' : ¬ (a.val + max 1 1 ≤ b.val) := hab
  show (1 + Nm σ p) a b = _
  simp only [Matrix.add_apply, Nm, Matrix.of_apply]
  rw [if_neg]
  · simp
  · rintro ⟨h2, h3⟩
    apply hab'
    rw [h3]; simp only [max_self]; exact h2

theorem Ysl_mem (q : Fin n → K) : Ysl σ q ∈ Uminus n K := by
  intro a b hab
  have hab' : ¬ (b < a) := hab
  show (1 + Mm σ q) a b = _
  simp only [Matrix.add_apply, Mm, Matrix.of_apply]
  rw [if_neg]
  · simp
  · rintro ⟨h2, h3⟩
    apply hab'
    rw [h3]; exact h2

/-- The Weyl element of an involution. -/
@[expose] def Wsl (σ : Equiv.Perm (Fin n)) (c : Fin n → K) : SL n K :=
  Xsl σ c * Ysl σ (fun a => -(c a)⁻¹) * Xsl σ c

theorem Wsl_val (hσ : ∀ a, σ (σ a) = a) (c : Fin n → K) (hc : ∀ a, c a ≠ 0) :
    ((Wsl σ c : SL n K) : Matrix (Fin n) (Fin n) K) = monM σ (Wf σ c) := by
  show (1 + Nm σ c) * (1 + Mm σ (fun a => -(c a)⁻¹)) * (1 + Nm σ c) = _
  exact one_add_Nm_Mm hσ c hc

end NikolovSegal.Quasisimple.LargeField.A
