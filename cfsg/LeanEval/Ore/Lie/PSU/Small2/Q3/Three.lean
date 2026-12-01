module

public import LeanEval.Ore.Lie.PSU.Small2.DataStubs
public import LeanEval.Ore.Lie.PSU.Small2.Q3.S33
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Vals
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Certs3
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Setup3
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Two

/-!
# `glData_three_q3`: GL data for `m = 3`, `q = 3`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.SU3
  CFSG.LeanEval.Ore.GLNielsen CFSG.LeanEval.Ore.SUn.Small2.Q3

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

theorem eval_ne_zero_of_coprime {p r : K[X]} {a : K} (hp : p = X - C a) (h : IsCoprime p r) :
    r.eval a ≠ 0 := by
  obtain ⟨u, v, huv⟩ := h
  intro h0
  have := congrArg (Polynomial.eval a) huv
  simp [hp, h0] at this

section Ctx

variable [CharP K 3] (θ : K) (hθ : θ ^ 2 = θ + 1) (hσq : ∀ x, σ x = x ^ 3)

theorem pL_eq : toPoly θ hθ pL = X - C θ := by
  rw [show pL = [fe 6, fe 1] from rfl, toPoly_lin, ev_fe6, C_neg, sub_eq_add_neg]

include hθ hσq in
theorem sL_eq : toPoly θ hθ sL = X - C (σ θ) := by
  rw [show sL = [fe 5, fe 1] from rfl, toPoly_lin, ev_fe5, sigma_theta θ hθ hσq]
  simp only [map_sub, map_one]
  ring

theorem Lf_eq : toPoly θ hθ Lf = (X - C θ) * toPoly θ hθ rL := by
  rw [← pL_eq θ hθ, ← toPoly_pmul]; exact (toPoly_peq θ hθ fact_pr).symm

theorem frev_Lf_eq : frev (toPoly θ hθ Lf) =
    cubic (F9.ev θ hθ (fe 2)) (F9.ev θ hθ (fe 3)) (F9.ev θ hθ (fe 7)) := by
  rw [frev_toPoly θ hθ frevOK_Lf, cubic_toPoly]
  exact toPoly_peq θ hθ frev_Lf

theorem Lg_eq : toPoly θ hθ Lg =
    cubic (F9.ev θ hθ (fe 1)) (F9.ev θ hθ (fe 3)) (F9.ev θ hθ (fe 5)) := by
  rw [cubic_toPoly]; rfl

theorem Lf_cubic : toPoly θ hθ Lf =
    cubic (F9.ev θ hθ (fe 2)) (F9.ev θ hθ (fe 5)) (F9.ev θ hθ (fe 6)) := by
  rw [cubic_toPoly]; rfl

include hσq in
theorem ureg_Lf : UReg σ (toPoly θ hθ Lf) := by
  unfold UReg
  rw [toPoly_map θ hθ hσq, frev_toPoly θ hθ frevOK_Lf_frob]
  exact coprime_of_pbez θ hθ bez_ureg_f

include hσq in
theorem ureg_Lg : UReg σ (toPoly θ hθ Lg) := by
  unfold UReg
  rw [toPoly_map θ hθ hσq, frev_toPoly θ hθ frevOK_Lg_frob]
  exact coprime_of_pbez θ hθ bez_ureg_g

theorem coeff0_Lf : (toPoly θ hθ Lf).coeff 0 = -1 := by
  rw [coeff_toPoly]; exact ev_fe2 θ hθ

include hσq in
theorem sigma_neg_one : σ (-1) = -1 := by rw [map_neg, map_one]

end Ctx

theorem det_pm_one [CharP K 3] (hσq : ∀ x, σ x = x ^ 3) {δ : K} (hδ : σ δ = δ) (hδ0 : δ ≠ 0) :
    δ = 1 ∨ δ = -1 := by
  rw [hσq] at hδ
  have : (δ - 1) * (δ + 1) = 0 := by
    have : δ * ((δ - 1) * (δ + 1)) = 0 := by linear_combination hδ
    exact (mul_eq_zero.1 this).resolve_left hδ0
  rcases mul_eq_zero.1 this with h | h
  · left; exact sub_eq_zero.1 h
  · right; exact eq_neg_of_add_eq_zero_left h

/-- **S3-3 packaging.** GL data for `m = 3`, `q = 3`. -/
theorem glDataStd_three_q3 {q : ℕ} (hq : q = 3) (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (l : GL (Fin 3) K)
    (hdet : (l : Matrix (Fin 3) (Fin 3) K).det = σ (l : Matrix (Fin 3) (Fin 3) K).det)
    (hnc : ∀ a : K, (l : Matrix (Fin 3) (Fin 3) K) ≠ a • 1) :
    GLDataStd σ 3 (l : Matrix (Fin 3) (Fin 3) K) := by
  subst hq
  haveI := Fintype.ofFinite K
  haveI : CharP K 3 := charP_three hK
  have hcard : Fintype.card K = 9 := by rw [← Nat.card_eq_fintype_card, hK]; norm_num
  obtain ⟨θ, hθ⟩ := exists_theta hK
  have hd0 : (l : Matrix (Fin 3) (Fin 3) K).det ≠ 0 :=
    (l.isUnit.map (Matrix.detMonoidHom (n := Fin 3) (R := K))).ne_zero
  have hneg1 : F9.ev θ hθ (fe 2) ≠ 0 := by rw [ev_fe2]; exact neg_ne_zero.2 one_ne_zero
  have hf0 : (toPoly θ hθ Lf).coeff 0 ≠ 0 := by rw [coeff0_Lf]; exact neg_ne_zero.2 one_ne_zero
  have hσ0 : σ ((toPoly θ hθ Lf).coeff 0) = (toPoly θ hθ Lf).coeff 0 := by
    rw [coeff0_Lf, map_neg, map_one]
  rcases det_pm_one hσq hdet.symm hd0 with h1 | h1
  · -- direct form
    left
    obtain ⟨B, E, hBE, hB, hE⟩ := factor3_I hcard θ hθ (l : Matrix (Fin 3) (Fin 3) K) hnc
      (by rw [h1, ev_fe2]; norm_num)
    rw [← Lf_cubic θ hθ] at hB
    have hBu : IsUnit B.det := isUnit_det_of_isCyc hB hf0
    refine ⟨B, toPoly θ hθ Lf, hBu, hB, ?_, ureg_Lf θ hθ hσq, hσ0, ?_⟩
    · rw [frev_Lf_eq]
      rw [hBE, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBu, Matrix.one_mul]; exact hE
    · have hp : (toPoly θ hθ pL).natDegree = 1 := by
        rw [natDegree_toPoly θ hθ (by decide) (by decide)]; rfl
      refine detFix_of_split (σ := σ) (p := toPoly θ hθ pL) (r := toPoly θ hθ rL) hB ?_
        (coprime_of_pbez θ hθ bez_pr) (by rw [hp]) ?_
      · rw [pL_eq, ← Lf_eq]
      · intro t
        refine ⟨t⁻¹, ?_⟩
        rw [hp]; simp
  · -- swap form
    right
    obtain ⟨B, E, hBE, hB, hE⟩ := factor3_II hcard θ hθ (l : Matrix (Fin 3) (Fin 3) K) hnc
      (by rw [h1, ev_fe2, ev_fe1]; norm_num)
    rw [← Lf_cubic θ hθ] at hB
    rw [← Lg_eq θ hθ] at hE
    have hBu : IsUnit B.det := isUnit_det_of_isCyc hB hf0
    have hfr : frev (toPoly θ hθ rL) = toPoly θ hθ (prev rL (fe 3)) := frev_toPoly θ hθ frevOK_rL
    have hg : (X - C (σ θ)) * frev (toPoly θ hθ rL) = toPoly θ hθ Lg := by
      rw [hfr, ← sL_eq θ hθ hσq, ← toPoly_pmul]; exact toPoly_peq θ hθ fact_g
    have hf : (X - C θ) * toPoly θ hθ rL = toPoly θ hθ Lf := (Lf_eq θ hθ).symm
    refine ⟨B, θ, toPoly θ hθ rL, hBu, by rw [hf]; exact hB, ?_, ?_, ?_, ?_, ?_⟩
    · exact eval_ne_zero_of_coprime (p := toPoly θ hθ pL) (pL_eq θ hθ) (coprime_of_pbez θ hθ bez_pr)
    · rw [hg]
      rw [hBE, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBu, Matrix.one_mul]; exact hE
    · rw [hf]; exact ureg_Lf θ hθ hσq
    · rw [hg]; exact ureg_Lg θ hθ hσq
    · rw [hf]; exact hσ0

theorem glData_three_q3 {q : ℕ} (hq : q = 3) (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (l : GL (Fin 3) K)
    (hdet : (l : Matrix (Fin 3) (Fin 3) K).det = σ (l : Matrix (Fin 3) (Fin 3) K).det)
    (hnc : ∀ a : K, (l : Matrix (Fin 3) (Fin 3) K) ≠ a • 1) :
    GLData σ 3 (l : Matrix (Fin 3) (Fin 3) K) :=
  Or.inl (glDataStd_three_q3 hq hσq hσ hK l hdet hnc)

end CFSG.LeanEval.Ore.SUn.Cell
