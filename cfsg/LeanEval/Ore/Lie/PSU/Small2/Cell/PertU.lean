module

public import LeanEval.Ore.Lie.PSU.Small.Cell4
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.NoncommRing

/-!
# Rank-one perturbation (piece C1, generic field)

If `Y ≠ 0` is in the skew space, there is a rank-one skew `U = c • e_{i,p}` such that `1 - Y U` is
invertible and `1 + U (1-YU)⁻¹ Y` is not scalar.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem adjM_single {n : Type} [DecidableEq n] (i p : n) (c : K) :
    adjM σ (Matrix.single i p c) = Matrix.single p i (σ c) := by
  ext a b
  simp only [adjM, Matrix.transpose_apply, Matrix.map_apply, Matrix.single_apply]
  by_cases h1 : i = b <;> by_cases h2 : p = a <;> simp [h1, h2]

theorem skew_single (i p : Fin m) (hip : i.val + p.val + 1 = m) (c : K) (hc : σ c = -c) :
    Jm K m * (c • Matrix.single i p (1 : K)) + adjM σ (c • Matrix.single i p (1 : K)) * Jm K m = 0 := by
  have e : c • Matrix.single i p (1 : K) = Matrix.single i p c := by
    ext a b; simp [Matrix.single_apply]
  rw [e, adjM_single]
  ext a b
  have hJ : ∀ x y : Fin m, Jm K m x y = if x.val + y.val + 1 = m then 1 else 0 := fun x y => rfl
  simp only [Matrix.add_apply, Matrix.zero_apply]
  by_cases hb : b = p <;> by_cases ha : a = p
  · subst hb; subst ha
    rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, hJ, hJ, if_pos (by omega),
      if_pos (by omega), hc]; ring
  · subst hb
    have hav : a.val ≠ b.val := fun h => ha (Fin.ext h)
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha, Matrix.mul_single_apply_same, hJ,
      if_neg (by omega)]; simp
  · subst ha
    have hbv : b.val ≠ a.val := fun h => hb (Fin.ext h)
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, Matrix.single_mul_apply_same, hJ,
      if_neg (by omega)]; simp
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, Matrix.single_mul_apply_of_ne _ _ _ _ _ ha]; simp

/-- core rank-one computation: `Z = Y e_{ip}` -/
theorem pert_algebra (i p : Fin m) (Y : Matrix (Fin m) (Fin m) K) (c : K) (hcy : 1 - c * Y p i ≠ 0) :
    ∃ E : Matrix (Fin m) (Fin m) K,
      (1 - Y * (c • Matrix.single i p (1 : K))) * E = 1 ∧
      E * (1 - Y * (c • Matrix.single i p (1 : K))) = 1 ∧
      1 + (c • Matrix.single i p (1 : K)) * E * Y =
        1 + (c / (1 - c * Y p i)) • (Matrix.single i p (1 : K) * Y) := by
  set κ := c / (1 - c * Y p i) with hκ
  have hκ' : κ * (1 - c * Y p i) = c := by rw [hκ]; field_simp
  set e := Matrix.single i p (1 : K) with he
  have hEZE : e * Y * e = Y p i • e := by
    rw [he, Matrix.single_mul_mul_single]
    ext a b; simp [Matrix.single_apply]
  have hZZ : (Y * e) * (Y * e) = Y p i • (Y * e) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc e, hEZE, Matrix.mul_smul]
  have hcoef : κ - c - c * κ * Y p i = 0 := by linear_combination hκ'
  have k1 : (1 - Y * (c • e)) * (1 + κ • (Y * e)) = 1 := by
    have : (1 - Y * (c • e)) * (1 + κ • (Y * e)) = 1 + (κ - c - c * κ * Y p i) • (Y * e) := by
      simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hZZ]
      module
    rw [this, hcoef, zero_smul, add_zero]
  have k2 : (1 + κ • (Y * e)) * (1 - Y * (c • e)) = 1 := by
    have : (1 + κ • (Y * e)) * (1 - Y * (c • e)) = 1 + (κ - c - c * κ * Y p i) • (Y * e) := by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZZ]
      module
    rw [this, hcoef, zero_smul, add_zero]
  refine ⟨1 + κ • (Y * e), k1, k2, ?_⟩
  have hEYE : e * (Y * e) * Y = Y p i • (e * Y) := by
    rw [← Matrix.mul_assoc, hEZE, Matrix.smul_mul]
  have h4 : (c • e) * (1 + κ • (Y * e)) * Y = (c + c * κ * Y p i) • (e * Y) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, Matrix.one_mul, hEYE]
    module
  rw [h4]
  have : c + c * κ * Y p i = κ := by linear_combination -hcoef
  rw [this]

theorem exists_pert (hm : 2 ≤ m) {c0 t1 t2 : K} (hc0 : c0 ≠ 0) (hc0s : σ c0 = -c0)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (h12 : t1 ≠ t2) (hf1 : σ t1 = t1) (hf2 : σ t2 = t2)
    (Y : Matrix (Fin m) (Fin m) K) (hY : Y ≠ 0) :
    ∃ U E : Matrix (Fin m) (Fin m) K, Jm K m * U + adjM σ U * Jm K m = 0 ∧
      (1 - Y * U) * E = 1 ∧ E * (1 - Y * U) = 1 ∧ ∀ a : K, 1 + U * E * Y ≠ a • 1 := by
  obtain ⟨p, j, hpj⟩ : ∃ p j, Y p j ≠ 0 := by
    by_contra h
    push Not at h
    exact hY (by ext a b; exact h a b)
  set i : Fin m := Fin.rev p with hi
  have hip : i.val + p.val + 1 = m := by
    have := p.isLt; simp [hi, Fin.val_rev]; omega
  obtain ⟨c, hc0', hcs, hcy⟩ : ∃ c : K, c ≠ 0 ∧ σ c = -c ∧ 1 - c * Y p i ≠ 0 := by
    by_cases h : 1 - t1 * c0 * Y p i = 0
    · refine ⟨t2 * c0, mul_ne_zero ht2 hc0, by rw [map_mul, hf2, hc0s]; ring, ?_⟩
      intro h2
      have h3 : (t2 - t1) * (c0 * Y p i) = 0 := by linear_combination h - h2
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h12 (sub_eq_zero.1 h4).symm
      · rw [mul_assoc, h4, mul_zero] at h; simp at h
    · exact ⟨t1 * c0, mul_ne_zero ht1 hc0, by rw [map_mul, hf1, hc0s]; ring, h⟩
  obtain ⟨E, hE1, hE2, hE3⟩ := pert_algebra i p Y c hcy
  refine ⟨c • Matrix.single i p (1 : K), E, skew_single i p hip c hcs, hE1, hE2, ?_⟩
  rw [hE3]
  intro a ha
  have hκ : c / (1 - c * Y p i) ≠ 0 := div_ne_zero hc0' hcy
  obtain ⟨i', hi'⟩ : ∃ i' : Fin m, i' ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff, h0] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 (by simpa [Fin.ext_iff] using h.symm)⟩
  have h1 := congrFun (congrFun ha i') i'
  have h2 := congrFun (congrFun ha i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi'] at h1
  simp at h1
  subst h1
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.single_mul_apply_same] at h2
  simp only [Matrix.one_apply, smul_eq_mul, one_mul, one_smul] at h2
  have : c / (1 - c * Y p i) * Y p j = 0 := by
    by_cases hij : i = j <;> simp [hij] at h2 ⊢ <;> assumption
  exact (mul_ne_zero hκ hpj) this

/-- core rank-one computation for the `radV` conjugation -/
theorem pertW_algebra (i p : Fin m) (X : Matrix (Fin m) (Fin m) K) (c : K) (hcy : 1 + c * X p i ≠ 0) :
    ∃ E : Matrix (Fin m) (Fin m) K,
      (1 + (c • Matrix.single i p (1 : K)) * X) * E = 1 ∧
      E * (1 + (c • Matrix.single i p (1 : K)) * X) = 1 ∧
      1 - X * E * (c • Matrix.single i p (1 : K)) =
        1 - (c / (1 + c * X p i)) • (X * Matrix.single i p (1 : K)) := by
  set κ := c / (1 + c * X p i) with hκ
  have hκ' : κ * (1 + c * X p i) = c := by rw [hκ]; field_simp
  set e := Matrix.single i p (1 : K) with he
  have hEZE : e * X * e = X p i • e := by
    rw [he, Matrix.single_mul_mul_single]
    ext a b; simp [Matrix.single_apply]
  have hZZ : (e * X) * (e * X) = X p i • (e * X) := by
    calc (e * X) * (e * X) = (e * X * e) * X := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hEZE, Matrix.smul_mul]
  have hcoef : c - κ - c * κ * X p i = 0 := by linear_combination -hκ'
  have k1 : (1 + (c • e) * X) * (1 - κ • (e * X)) = 1 := by
    have : (1 + (c • e) * X) * (1 - κ • (e * X)) = 1 + (c - κ - c * κ * X p i) • (e * X) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hZZ]
      module
    rw [this, hcoef, zero_smul, add_zero]
  have k2 : (1 - κ • (e * X)) * (1 + (c • e) * X) = 1 := by
    have : (1 - κ • (e * X)) * (1 + (c • e) * X) = 1 + (c - κ - c * κ * X p i) • (e * X) := by
      simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hZZ]
      module
    rw [this, hcoef, zero_smul, add_zero]
  refine ⟨1 - κ • (e * X), k1, k2, ?_⟩
  have hXEX : X * e * X * e = X p i • (X * e) := by
    calc X * e * X * e = X * (e * X * e) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hEZE, Matrix.mul_smul]
  have h4 : X * (1 - κ • (e * X)) * (c • e) = (c - c * κ * X p i) • (X * e) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, ← Matrix.mul_assoc]
    rw [hXEX]
    module
  rw [h4]
  have : c - c * κ * X p i = κ := by linear_combination hcoef
  rw [this]

theorem exists_pertW (hm : 2 ≤ m) {c0 t1 t2 : K} (hc0 : c0 ≠ 0) (hc0s : σ c0 = -c0)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (h12 : t1 ≠ t2) (hf1 : σ t1 = t1) (hf2 : σ t2 = t2)
    (X : Matrix (Fin m) (Fin m) K) (hX : X ≠ 0) :
    ∃ V E : Matrix (Fin m) (Fin m) K, Jm K m * V + adjM σ V * Jm K m = 0 ∧
      (1 + V * X) * E = 1 ∧ E * (1 + V * X) = 1 ∧ ∀ a : K, 1 - X * E * V ≠ a • 1 := by
  obtain ⟨r, i, hri⟩ : ∃ r i, X r i ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (by ext a b; exact h a b)
  set p : Fin m := Fin.rev i with hp
  have hip : i.val + p.val + 1 = m := by
    have := i.isLt; simp [hp, Fin.val_rev]; omega
  obtain ⟨c, hc0', hcs, hcy⟩ : ∃ c : K, c ≠ 0 ∧ σ c = -c ∧ 1 + c * X p i ≠ 0 := by
    by_cases h : 1 + t1 * c0 * X p i = 0
    · refine ⟨t2 * c0, mul_ne_zero ht2 hc0, by rw [map_mul, hf2, hc0s]; ring, ?_⟩
      intro h2
      have h3 : (t2 - t1) * (c0 * X p i) = 0 := by linear_combination h2 - h
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h12 (sub_eq_zero.1 h4).symm
      · rw [mul_assoc, h4, mul_zero] at h; simp at h
    · exact ⟨t1 * c0, mul_ne_zero ht1 hc0, by rw [map_mul, hf1, hc0s]; ring, h⟩
  obtain ⟨E, hE1, hE2, hE3⟩ := pertW_algebra i p X c hcy
  refine ⟨c • Matrix.single i p (1 : K), E, skew_single i p hip c hcs, hE1, hE2, ?_⟩
  rw [hE3]
  intro a ha
  have hκ : c / (1 + c * X p i) ≠ 0 := div_ne_zero hc0' hcy
  obtain ⟨j', hj'⟩ : ∃ j' : Fin m, j' ≠ p := by
    by_cases h0 : p.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff, h0] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 (by simpa [Fin.ext_iff] using h.symm)⟩
  have h1 := congrFun (congrFun ha j') j'
  have h2 := congrFun (congrFun ha r) p
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj'] at h1
  simp at h1
  subst h1
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_single_apply_same] at h2
  simp only [Matrix.one_apply, smul_eq_mul, mul_one, one_smul] at h2
  have : c / (1 + c * X p i) * X r i = 0 := by
    by_cases hrp : r = p <;> simp [hrp] at h2 ⊢ <;> assumption
  exact (mul_ne_zero hκ hri) this

end CFSG.LeanEval.Ore.SUn.Small2
