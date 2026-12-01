module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelBridge

/-!
# Scalar fix and transport for the `SU₆ θ ≃* SUₙ θ 6` bridge (`²E₆(4)`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open Matrix CFSG.LeanEval.Ore.SUn CFSG.LeanEval.Ore.TwistedE6Core
open scoped MatrixGroups

variable {k : Type} [Field k] [CharP k 2] (θ : k →+* k)

theorem Jn6_mul_self : (Jn 6 : Matrix (Fin 6) (Fin 6) k) * Jn 6 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Jn, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem det_adjN (M : Matrix (Fin 6) (Fin 6) k) : (adjN θ M).det = θ M.det := by
  rw [adjN, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- scalar in `GL₆` -/
def scalGL (a : kˣ) : GL (Fin 6) k :=
  Units.map (algebraMap k (Matrix (Fin 6) (Fin 6) k)).toMonoidHom a

theorem scalGL_val (a : kˣ) : ((scalGL a : GL (Fin 6) k) : Matrix (Fin 6) (Fin 6) k) = (a : k) • 1 := by
  simp [scalGL, Algebra.algebraMap_eq_smul_one]

theorem scalGL_comm (a : kˣ) (A : GL (Fin 6) k) : scalGL a * A = A * scalGL a := by
  apply Units.ext
  simp only [Units.val_mul, scalGL_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem exists_SUn_conj (hθ4 : ∀ c, θ c = c ^ 4) {c : GL (Fin 6) k}
    (hc : c ∈ Un θ 6) :
    ∃ c' ∈ SUn θ 6, ∀ A : GL (Fin 6) k, c' * A * c'⁻¹ = c * A * c⁻¹ := by
  have hJJ : (Jn 6 : Matrix (Fin 6) (Fin 6) k) * Jn 6 = 1 := Jn6_mul_self
  have hJd : (Jn 6 : Matrix (Fin 6) (Fin 6) k).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hJJ
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  obtain ⟨d, hdv⟩ : ∃ d : kˣ, (d : k) = (c : Matrix (Fin 6) (Fin 6) k).det :=
    ⟨((Matrix.isUnit_iff_isUnit_det (c : Matrix (Fin 6) (Fin 6) k)).1 c.isUnit).unit, rfl⟩
  have h1 : (d : k) * θ d = 1 := by
    have := congrArg Matrix.det (show adjN θ (c : Matrix (Fin 6) (Fin 6) k) * Jn 6 *
      (c : Matrix (Fin 6) (Fin 6) k) = Jn 6 from hc)
    rw [Matrix.det_mul, Matrix.det_mul, det_adjN, ← hdv] at this
    have h2 : ((d : k) * θ d) * (Jn 6 : Matrix (Fin 6) (Fin 6) k).det =
        1 * (Jn 6 : Matrix (Fin 6) (Fin 6) k).det := by linear_combination this
    exact mul_right_cancel₀ hJd h2
  have h5 : (d : k) ^ 5 = 1 := by rw [hθ4] at h1; linear_combination h1
  set s : GL (Fin 6) k := scalGL d⁻¹ with hs
  have hsU : s ∈ Un θ 6 := by
    show adjN θ (s : Matrix (Fin 6) (Fin 6) k) * Jn 6 * (s : Matrix (Fin 6) (Fin 6) k) =
      Jn 6
    rw [hs, scalGL_val]
    have : adjN θ (((d⁻¹ : kˣ) : k) • (1 : Matrix (Fin 6) (Fin 6) k)) =
        (θ ((d⁻¹ : kˣ) : k)) • 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [adjN, Matrix.one_apply]
      · simp [adjN, Matrix.one_apply, hij, Ne.symm hij]
    rw [this]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    have : θ ((d⁻¹ : kˣ) : k) * ((d⁻¹ : kˣ) : k) = 1 := by
      rw [hθ4, Units.val_inv_eq_inv_val, ← pow_succ, inv_pow, h5, inv_one]
    rw [mul_comm, this, one_smul]
  have hdet : ((c * s : GL (Fin 6) k) : Matrix (Fin 6) (Fin 6) k).det = 1 := by
    rw [Units.val_mul, Matrix.det_mul, ← hdv, hs, scalGL_val, Matrix.det_smul, Matrix.det_one,
      mul_one, Units.val_inv_eq_inv_val]
    simp only [Fintype.card_fin]
    have hd0 := d.ne_zero
    have : (d : k) * ((d : k)⁻¹) ^ 6 = ((d : k) ^ 5)⁻¹ := by field_simp
    rw [this, h5, inv_one]
  refine ⟨c * s, ⟨(Un θ 6).mul_mem hc hsU, hdet⟩, fun A => ?_⟩
  rw [_root_.mul_inv_rev]
  calc c * s * A * (s⁻¹ * c⁻¹) = c * (s * A * s⁻¹) * c⁻¹ := by group
    _ = c * A * c⁻¹ := by
      rw [scalGL_comm, mul_inv_cancel_right]

/-- transport of a conjugation statement from `SUₙ` to `SU₆` -/
theorem SU6_of_SUn (hθ4 : ∀ c, θ c = c ^ 4) (P : GL (Fin 6) k → Prop)
    (h : ∀ A ∈ SUn θ 6, A ≠ 1 → ∃ c ∈ Un θ 6, P (c * A * c⁻¹)) :
    ∀ A : SU6 θ, A ≠ 1 → ∃ c : SU6 θ,
      P ((su6EquivSUn (θ := θ) CharTwo.two_eq_zero (c * A * c⁻¹) : SUn θ 6) : GL (Fin 6) k) := by
  intro A hA
  set e := su6EquivSUn (θ := θ) CharTwo.two_eq_zero
  have hA' : (e A : GL (Fin 6) k) ≠ 1 := by
    intro h1
    apply hA
    apply e.injective
    apply Subtype.ext
    simpa using h1
  obtain ⟨c, hc, hP⟩ := h _ (e A).2 hA'
  obtain ⟨c', hc', hconj⟩ := exists_SUn_conj θ hθ4 hc
  refine ⟨e.symm ⟨c', hc'⟩, ?_⟩
  have : ((e (e.symm ⟨c', hc'⟩ * A * (e.symm ⟨c', hc'⟩)⁻¹) : SUn θ 6) : GL (Fin 6) k) =
      c' * (e A : GL (Fin 6) k) * c'⁻¹ := by
    simp
  rw [this, hconj]; exact hP

end CFSG.LeanEval.Ore
