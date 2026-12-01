module

public import LeanEval.Ore.Lie.PSU.Small2.DataStubs
public import LeanEval.Ore.Lie.GLNielsen.GL2
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Frev
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Alpha

/-!
# `glData_two_ge3`: GL data for `m = 2`, `q ≥ 3`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.SU3
  CFSG.LeanEval.Ore.GLNielsen CFSG.LeanEval.Ore.SUn.Small2.Q3

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {q : ℕ}

theorem coprime_pair {a b c d : K} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    IsCoprime ((X - C a) * (X - C b)) ((X - C c) * (X - C d)) :=
  IsCoprime.mul_left (IsCoprime.mul_right (coprime_X_sub_C hac) (coprime_X_sub_C had))
    (IsCoprime.mul_right (coprime_X_sub_C hbc) (coprime_X_sub_C hbd))

theorem isUnit_det_of_isCyc {n : ℕ} {a : Matrix (Fin n) (Fin n) K} {f : K[X]} (h : IsCyc a f)
    (hf0 : f.coeff 0 ≠ 0) : IsUnit a.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, h.1, Fintype.card_fin]
  exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hf0)

theorem sq_ne_one_of (hσ : ∀ x, σ (σ x) = x) {α : K} (h : σ α ≠ α) : α ^ 2 ≠ 1 := by
  intro h2
  rcases mul_self_eq_one_iff.1 (by rw [← sq]; exact h2 : α * α = 1) with h1 | h1
  · exact h (by rw [h1, map_one])
  · exact h (by rw [h1, map_neg, map_one])

theorem lin2_facts (c d : K) : ((X - C c) * (X - C d) : K[X]).Monic ∧
    ((X - C c) * (X - C d) : K[X]).natDegree = 2 ∧ ((X - C c) * (X - C d) : K[X]).coeff 0 = c * d := by
  refine ⟨(monic_X_sub_C c).mul (monic_X_sub_C d), ?_, ?_⟩
  · rw [natDegree_mul (X_sub_C_ne_zero c) (X_sub_C_ne_zero d)]; simp
  · rw [mul_coeff_zero]; simp

theorem ureg_f (hσ : ∀ x, σ (σ x) = x) {α : K} (hα0 : α ≠ 0) (hσ0 : σ α ≠ 0) (hne : σ α ≠ α)
    (hN : α * σ α ≠ 1) : UReg σ ((X - C α) * (X - C (σ α))) := by
  unfold UReg
  have e : ((X - C α) * (X - C (σ α))).map σ = (X - C (σ α)) * (X - C α) := by
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_C, hσ α]
  rw [e, frev_mul _ _ (by simpa using hσ0) (by simpa using hα0), frev_X_sub_C _ hσ0,
    frev_X_sub_C _ hα0]
  have hs1 := sq_ne_one_of hσ hne
  have hs2 : (σ α) ^ 2 ≠ 1 := sq_ne_one_of hσ (by rw [hσ]; exact fun h => hne h.symm)
  refine coprime_pair ?_ ?_ ?_ ?_
  · intro h; apply hN
    have h' : α * σ α = (σ α)⁻¹ * σ α := congrArg (fun x => x * σ α) h
    rw [inv_mul_cancel₀ hσ0] at h'; exact h'
  · intro h; apply hs1; rw [sq]
    have h' : α * α = α⁻¹ * α := congrArg (fun x => x * α) h
    rw [inv_mul_cancel₀ hα0] at h'; exact h'
  · intro h; apply hs2; rw [sq]
    have h' : σ α * σ α = (σ α)⁻¹ * σ α := congrArg (fun x => x * σ α) h
    rw [inv_mul_cancel₀ hσ0] at h'; exact h'
  · intro h; apply hN
    have h' : α * σ α = α * α⁻¹ := congrArg (fun x => α * x) h
    rw [mul_inv_cancel₀ hα0] at h'; exact h'

theorem ureg_g (hσ : ∀ x, σ (σ x) = x) {α : K} (hα0 : α ≠ 0) (hσ0 : σ α ≠ 0) (hne : σ α ≠ α)
    (hN : α * σ α ≠ 1) : UReg σ ((X - C (σ α)) * (X - C (σ α)⁻¹)) := by
  unfold UReg
  have e : ((X - C (σ α)) * (X - C (σ α)⁻¹)).map σ = (X - C α) * (X - C α⁻¹) := by
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_C, hσ α, map_inv₀, hσ α]
  rw [e, frev_mul _ _ (by simpa using hα0) (by simpa using inv_ne_zero hα0), frev_X_sub_C _ hα0,
    frev_X_sub_C _ (inv_ne_zero hα0), inv_inv]
  refine coprime_pair ?_ ?_ ?_ ?_
  · intro h; apply hN
    have h' : α * σ α = α * α⁻¹ := congrArg (fun x => α * x) h
    rw [mul_inv_cancel₀ hα0] at h'; exact h'
  · exact hne
  · exact fun h => hne (inv_injective h)
  · intro h; apply hN
    have h' : α * σ α = (σ α)⁻¹ * σ α := by
      have := congrArg (fun x => x * σ α) h
      simpa [mul_comm] using this.symm
    rw [inv_mul_cancel₀ hσ0] at h'; exact h'

theorem glDataStd_two_ge3 (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) (l : GL (Fin 2) K)
    (hdet : (l : Matrix (Fin 2) (Fin 2) K).det = σ (l : Matrix (Fin 2) (Fin 2) K).det)
    (hnc : ∀ a : K, (l : Matrix (Fin 2) (Fin 2) K) ≠ a • 1) :
    GLDataStd σ 2 (l : Matrix (Fin 2) (Fin 2) K) := by
  have hnc' : ¬ ∃ c : K, (l : Matrix (Fin 2) (Fin 2) K) = c • 1 := fun ⟨c, hc⟩ => hnc c hc
  have hd0 : (l : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    have := l.isUnit.map (Matrix.detMonoidHom (n := Fin 2) (R := K))
    exact this.ne_zero
  by_cases hd1 : (l : Matrix (Fin 2) (Fin 2) K).det = 1
  · left
    obtain ⟨δ, hδ, hδ0, hδ1⟩ := exists_delta (σ := σ) hσq hK hq
    obtain ⟨α, hαδ, hne⟩ := exists_alpha hσq hσ hK hq hδ hδ0
    have hα0 : α ≠ 0 := by rintro rfl; apply hδ0; rw [← hαδ]; simp
    have hσ0 : σ α ≠ 0 := fun h => hα0 (by rw [← hσ α, h, map_zero])
    have hN : α * σ α ≠ 1 := by rw [hαδ]; exact hδ1
    set f : K[X] := (X - C α) * (X - C (σ α)) with hf
    obtain ⟨hfm, hfd, hf0⟩ := lin2_facts α (σ α)
    have hfr : frev f = (X - C α⁻¹) * (X - C (σ α)⁻¹) := by
      rw [hf, frev_mul _ _ (by simpa using hα0) (by simpa using hσ0), frev_X_sub_C _ hα0,
        frev_X_sub_C _ hσ0]
    obtain ⟨gm, gd, g0⟩ := lin2_facts α⁻¹ (σ α)⁻¹
    have hdet' : (l : Matrix (Fin 2) (Fin 2) K).det = f.coeff 0 * (frev f).coeff 0 := by
      rw [hfr, g0, hf0, hd1]
      calc (1 : K) = (α * σ α) * (α * σ α)⁻¹ := (mul_inv_cancel₀ (by rwa [hαδ])).symm
        _ = _ := by rw [mul_inv]
    obtain ⟨B, E, hBE, hB, hE⟩ := gl2_factor_a α (σ α) (fun h => hne h.symm) f (frev f) hf
      (by rw [hfr]; exact gm) (by rw [hfr]; exact gd) (by rw [hfr, g0]; exact mul_ne_zero (inv_ne_zero hα0) (inv_ne_zero hσ0))
      (l : Matrix (Fin 2) (Fin 2) K) hnc' hdet'
    have hBu : IsUnit B.det := isUnit_det_of_isCyc hB (by rw [hf0]; exact mul_ne_zero hα0 hσ0)
    refine ⟨B, f, hBu, hB, ?_, ureg_f hσ hα0 hσ0 hne hN, ?_, ?_⟩
    · rw [hBE, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBu, Matrix.one_mul]; exact hE
    · rw [hf0, map_mul, hσ]; ring
    · refine detFix_of_split (p := X - C α) (r := X - C (σ α)) hB hf (coprime_X_sub_C (fun h => hne h.symm)) (by simp) ?_
      intro t
      refine ⟨t⁻¹, ?_⟩
      simp
  · right
    set δ := (l : Matrix (Fin 2) (Fin 2) K).det with hδdef
    obtain ⟨α, hαδ, hne⟩ := exists_alpha hσq hσ hK hq hdet.symm hd0
    have hα0 : α ≠ 0 := by rintro rfl; apply hd0; rw [← hαδ]; simp
    have hσ0 : σ α ≠ 0 := fun h => hα0 (by rw [← hσ α, h, map_zero])
    have hN : α * σ α ≠ 1 := by rw [hαδ]; exact hd1
    set h : K[X] := X - C (σ α) with hh
    have hfr : frev h = X - C (σ α)⁻¹ := frev_X_sub_C _ hσ0
    obtain ⟨hfm, hfd, hf0⟩ := lin2_facts α (σ α)
    obtain ⟨gm, gd, g0⟩ := lin2_facts (σ α) (σ α)⁻¹
    have hg0' : (σ α) * (σ α)⁻¹ = 1 := mul_inv_cancel₀ hσ0
    obtain ⟨B, E, hBE, hB, hE⟩ := gl2_factor_a α (σ α) (fun h => hne h.symm)
      ((X - C α) * h) ((X - C (σ α)) * frev h) rfl
      (by rw [hfr]; exact gm) (by rw [hfr]; exact gd)
      (by rw [hfr, g0, hg0']; exact one_ne_zero)
      (l : Matrix (Fin 2) (Fin 2) K) hnc' (by
        rw [hfr, g0, hg0', hh, hf0, mul_one, hαδ])
    have hBu : IsUnit B.det := isUnit_det_of_isCyc hB (by rw [hh, hf0]; exact mul_ne_zero hα0 hσ0)
    refine ⟨B, α, h, hBu, hB, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hh, sub_eq_zero]; exact fun h => hne h.symm
    · rw [hBE, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBu, Matrix.one_mul]; exact hE
    · rw [hh]; exact ureg_f hσ hα0 hσ0 hne hN
    · rw [hfr]; exact ureg_g hσ hα0 hσ0 hne hN
    · rw [hh, hf0, map_mul, hσ]; ring

theorem glData_two_ge3 (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) (l : GL (Fin 2) K)
    (hdet : (l : Matrix (Fin 2) (Fin 2) K).det = σ (l : Matrix (Fin 2) (Fin 2) K).det)
    (hnc : ∀ a : K, (l : Matrix (Fin 2) (Fin 2) K) ≠ a • 1) :
    GLData σ 2 (l : Matrix (Fin 2) (Fin 2) K) :=
  Or.inl (glDataStd_two_ge3 hσq hσ hK hq l hdet hnc)

end CFSG.LeanEval.Ore.SUn.Cell
