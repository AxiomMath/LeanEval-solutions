module

public import LeanEval.Ore.Lie.PSU.Small2.DataBundle
public import LeanEval.Ore.Lie.PSU.Small2.SwapBlock
public import LeanEval.Ore.Lie.GLNielsen.FrevCop

/-!
# `SwapBundle` from the swap GL data (P2)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.GLNielsen
  CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] {σ : K →+* K} {n : ℕ}

theorem coprime_X_sub_C_of_eval {q : K[X]} {a : K} (h : q.eval a ≠ 0) : IsCoprime (X - C a) q := by
  exact (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.2
    (fun hd => h (Polynomial.dvd_iff_isRoot.1 hd))

theorem eval_ne_of_coprime {f g : K[X]} (h : IsCoprime f g) {x : K} (hg : g.eval x = 0) :
    f.eval x ≠ 0 := by
  obtain ⟨u, v, e⟩ := h
  intro hf
  have := congrArg (Polynomial.eval x) e
  simp [hf, hg] at this

theorem swapBundle_of_cyc (l : GL (Fin (1 + n)) K) (a : Matrix (Fin (1 + n)) (Fin (1 + n)) K)
    (α : K) (h : K[X]) (hu : IsUnit a.det) (hA : IsCyc a ((X - C α) * h)) (hh : h.eval α ≠ 0)
    (hB : IsCyc (a⁻¹ * (l : Matrix (Fin (1 + n)) (Fin (1 + n)) K)) ((X - C (σ α)) * frev h))
    (hur1 : UReg σ ((X - C α) * h)) (hur2 : UReg σ ((X - C (σ α)) * frev h))
    (hf0σ : σ (((X - C α) * h).coeff 0) = ((X - C α) * h).coeff 0) :
    SwapBundle σ (1 + n) l := by
  obtain ⟨a', rfl⟩ : ∃ a' : GL (Fin (1 + n)) K, Units.val a' = a :=
    ⟨Matrix.nonsingInvUnit a hu, rfl⟩
  have hB' : IsCyc ((a'⁻¹ * l : GL (Fin (1 + n)) K) : Matrix (Fin (1 + n)) (Fin (1 + n)) K)
      ((X - C (σ α)) * frev h) := by
    simpa [Matrix.coe_units_inv] using hB
  set f : K[X] := (X - C α) * h with hf
  have hfm : f.Monic := hA.monic
  have hhm : h.Monic := Polynomial.Monic.of_mul_monic_left (monic_X_sub_C α) hfm
  have hdeta : (a' : Matrix (Fin (1 + n)) (Fin (1 + n)) K).det = (-1) ^ (1 + n) * f.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hA.1]; simp
  have hf0 : f.coeff 0 ≠ 0 := by
    intro h0
    have := (Matrix.isUnit_iff_isUnit_det (a' : Matrix (Fin (1 + n)) (Fin (1 + n)) K)).1 a'.isUnit
    rw [hdeta, h0, mul_zero] at this
    exact not_isUnit_zero this
  have hf0' : f.coeff 0 = -α * h.coeff 0 := by
    rw [hf, Polynomial.mul_coeff_zero]; simp
  have hα : α ≠ 0 := by intro h0; apply hf0; rw [hf0', h0]; simp
  have hh0 : h.coeff 0 ≠ 0 := by intro h0; apply hf0; rw [hf0', h0]; simp
  have hσα : σ α ≠ 0 := (map_ne_zero σ).2 hα
  have hdeg : h.natDegree = n := by
    have h1 := hA.natDegree_eq
    rw [hf, Polynomial.natDegree_mul (X_sub_C_ne_zero α) hhm.ne_zero, natDegree_X_sub_C] at h1
    simp at h1; omega
  have hgm : (frev h).Monic := frev_monic hhm hh0
  have hgdeg : (frev h).natDegree = n := by rw [frev_natDegree hh0, hdeg]
  obtain ⟨C0, hC0⟩ := exists_isCyc (ι := Fin n) hgm (by simp [hgdeg])
  -- coprimality
  have hα' : α⁻¹ ≠ 0 := inv_ne_zero hα
  have hcop1 : IsCoprime (X - C α⁻¹) (frev h) :=
    coprime_X_sub_C_of_eval ((eval_frev_ne hh0 hα').2 (by rwa [inv_inv]))
  have hcop2 : IsCoprime (X - C (σ α)) (frev h) := by
    have hF0 : (f.map σ).coeff 0 ≠ 0 := by rw [coeff_map]; exact (map_ne_zero σ).2 hf0
    have hz : (frev (f.map σ)).eval (σ α)⁻¹ = 0 := by
      by_contra hne
      have := (eval_frev_ne hF0 (inv_ne_zero hσα)).1 hne
      rw [inv_inv, Polynomial.eval_map, hf, eval₂_hom] at this
      apply this
      simp [Polynomial.eval_mul]
    have h1 := eval_ne_of_coprime hur1 hz
    have h2 : h.eval (σ α)⁻¹ ≠ 0 := by
      intro h0; apply h1; rw [hf, eval_mul, h0, mul_zero]
    exact coprime_X_sub_C_of_eval ((eval_frev_ne hh0 hσα).2 h2)
  have hXa0 : (X - C α).coeff 0 ≠ 0 := by simpa using hα
  have hfrev : frev f = (X - C α⁻¹) * frev h := by
    rw [hf, frev_mul hXa0 hh0, frev_X_sub_C hα]
  have hAi : IsCyc ((a'⁻¹ : GL (Fin (1 + n)) K) : Matrix (Fin (1 + n)) (Fin (1 + n)) K) (frev f) := by
    have := isCyc_inv_frev hA hf0
    rwa [← Matrix.coe_units_inv] at this
  have hD1c : IsCyc (blk C0 α⁻¹) (frev f) := by rw [hfrev]; exact isCyc_blk hC0 _ hcop1
  have hD2c : IsCyc (blk C0 (σ α)) ((X - C (σ α)) * frev h) := isCyc_blk hC0 _ hcop2
  obtain ⟨R, hR⟩ := isCyc_conj hAi hD1c
  obtain ⟨R', hR'⟩ := isCyc_conj hB' hD2c
  have hD1v : ((R * a'⁻¹ * R⁻¹ : GL (Fin (1 + n)) K) : Matrix (Fin (1 + n)) (Fin (1 + n)) K) =
      blk C0 α⁻¹ := by
    rw [Units.val_mul, Units.val_mul]; exact hR.symm
  have hD2v : ((R' * (a'⁻¹ * l) * R'⁻¹ : GL (Fin (1 + n)) K) :
      Matrix (Fin (1 + n)) (Fin (1 + n)) K) = blk C0 (σ α) := by
    rw [Units.val_mul, Units.val_mul]; exact hR'.symm
  have hgm : ((X - C (σ α)) * frev h).Monic := (monic_X_sub_C _).mul hgm
  have hg0 : ((X - C (σ α)) * frev h).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero (by simpa using hσα) (by rw [coeff_zero_frev hhm hh0]; exact inv_ne_zero hh0)
  have hFm := frev_monic hgm hg0
  have hF0 : (frev ((X - C (σ α)) * frev h)).coeff 0 ≠ 0 := by
    rw [coeff_zero_frev hgm hg0]; exact inv_ne_zero hg0
  have hurF := ureg_frev hgm hg0 hur2
  have hBF : ((a'⁻¹ * l : GL (Fin (1 + n)) K) : Matrix (Fin (1 + n)) (Fin (1 + n)) K).charpoly =
      frev (frev ((X - C (σ α)) * frev h)) := by
    rw [hB'.1, frev_frev hgm hg0]
  refine ⟨e0 n, a', R, R', R * a'⁻¹ * R⁻¹, R' * (a'⁻¹ * l) * R'⁻¹, α, hα, rfl, rfl, ?_, ?_, ?_, ?_,
    fun X h => hU_of_ureg σ a' f hA.1 hur1 X h,
    fun Y h => hV_of_ureg σ a' l _ hFm hF0 hBF hurF Y h,
    det_sub_one_a σ a' f hA.1 hur1, det_sub_one_b σ a' l _ hFm hF0 hBF hurF⟩
  · rw [hD1v]; exact blk_mul_P0 C0 _
  · rw [hD1v]; exact P0_mul_blk C0 _
  · rw [hD2v, hD1v]; exact blk_add_P0 C0 _ _
  · rw [hdeta, map_mul, map_pow, map_neg, map_one, hf0σ]

end CFSG.LeanEval.Ore.SUn.Cell
