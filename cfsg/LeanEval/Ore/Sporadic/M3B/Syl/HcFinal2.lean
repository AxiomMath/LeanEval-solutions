module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcFinal

/-!
# M-3B P9 (Sylow-2 data): `hcls` and `hcls8`
-/

public section

set_option maxRecDepth 400000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix Module UPure CFSG.AGLEmbedding.Norton.MON5_7

/-- `w0 = (gen1 * gen2²)^10`, `u0 = -w0` as words -/
@[expose] noncomputable def W0 : GL (Fin 12) (ZMod 3) := evalW g0 W0W
@[expose] noncomputable def U0 : GL (Fin 12) (ZMod 3) := evalW g0 U0W

theorem bW0 : ∀ c ∈ W0W, c / 2 < 3 := by decide +kernel
theorem bU0 : ∀ c ∈ U0W, c / 2 < 3 := by decide +kernel

theorem cM_wMat : cM 128 wMat = W0P := by decide +kernel
theorem cM_negwMat : cM 128 (-wMat) = U0P := by decide +kernel

theorem W0_val : (W0 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = wMat := by
  have h := pk_word W0W bW0
  rw [W0P_eq, ← cM_wMat] at h
  exact (cM_inj (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) h).symm

theorem U0_val : (U0 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = -wMat := by
  have h := pk_word U0W bU0
  rw [U0P_eq, ← cM_negwMat] at h
  exact (cM_inj (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) h).symm

theorem mfix_W0 : mfix W0 = 4 := by
  rw [mfix_eq_finrank_ker', W0_val]; exact fixdim_w

theorem mfix_U0 : mfix U0 = 8 := by
  rw [mfix_eq_finrank_ker', U0_val]; exact fixdim_u

theorem mfix_neg_one_z3 : mfix (-1 : GL (Fin 12) (ZMod 3)) = 0 := by
  rw [mfix_eq_finrank_ker']
  have h : (((-1 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) = 1 := by
    rw [Units.val_neg, Units.val_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> decide
  rw [h, Matrix.toLin'_one]
  have : LinearMap.ker (LinearMap.id : (Fin 12 → ZMod 3) →ₗ[ZMod 3] (Fin 12 → ZMod 3)) = ⊥ :=
    LinearMap.ker_id
  rw [this]
  exact finrank_bot (ZMod 3) (Fin 12 → ZMod 3)

theorem W0_mem : W0 ∈ rhoH0.range := by
  rw [← Kof_g0]
  exact evalW_mem g0 3 (Kof g0 3) (fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩) W0W bW0

theorem evalW_g0_mem (w : List ℕ) (hw : ∀ c ∈ w, c / 2 < 3) : evalW g0 w ∈ rhoH0.range := by
  rw [← Kof_g0]
  exact evalW_mem g0 3 (Kof g0 3) (fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩) w hw

theorem nfr_zero (c : ℕ → GL (Fin 12) (ZMod 3)) : ∀ d k, nfr c d k 0 = 1
  | 0, k => by simp [nfr]
  | d + 1, k => by simp [nfr, nfr_zero c d (k + 1)]

/-- the three classes of involutions of `R` -/
theorem inv_class {A : GL (Fin 12) (ZMod 3)} (hA : A ∈ rhoH0.range) (h2 : orderOf A = 2) :
    A = -1 ∨ (∃ h ∈ rhoH0.range, A = h * W0 * h⁻¹) ∨ (∃ h ∈ rhoH0.range, A = h * U0 * h⁻¹) := by
  obtain ⟨g, hg, hT⟩ := inv_conj_into_Tbar hA h2
  obtain ⟨v, hv, hx⟩ := pcT_nf gT 14 pc_h1 pc_h2 14 0 (by norm_num) _ hT
  have hA1 : A ≠ 1 := by
    intro h; rw [h, orderOf_one] at h2; omega
  have hsq : (g⁻¹ * A * g) * (g⁻¹ * A * g) = 1 := by
    have : A * A = 1 := by rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.1 (by rw [h2])
    calc (g⁻¹ * A * g) * (g⁻¹ * A * g) = g⁻¹ * (A * A) * g := by group
      _ = 1 := by rw [this]; group
  have hx1 : g⁻¹ * A * g ≠ 1 := by
    intro h
    apply hA1
    have e : A = g * (g⁻¹ * A * g) * g⁻¹ := by group
    rw [e, h]; group
  have hv0 : v ≠ 0 := by
    intro h; apply hx1; rw [hx, h, nfr_zero]
  rw [hx] at hsq
  have hIv := (inv_in_Iv v hv hsq).resolve_left hv0
  obtain ⟨r, hr, hr1⟩ := Iv_cover v hIv
  have hok := List.all_eq_true.1 clsL_ok r hr
  have hbr : ∀ c ∈ r.2.2, c / 2 < 3 := by
    unfold clsChk at hok
    rw [Bool.and_eq_true] at hok
    exact fun c hc => of_decide_eq_true (List.all_eq_true.1 hok.1 c hc)
  have hspec := clsChk_spec r.1 r.2.1 r.2.2 (hr1 ▸ hv) hok
  rw [hr1] at hspec
  have hH : evalW g0 r.2.2 ∈ rhoH0.range := evalW_g0_mem _ hbr
  have hAx : A = g * (g⁻¹ * A * g) * g⁻¹ := by group
  have hconj : ∀ (T : GL (Fin 12) (ZMod 3)), (nfr gT 14 0 v * evalW g0 r.2.2 = evalW g0 r.2.2 * T) →
      A = (g * evalW g0 r.2.2) * T * (g * evalW g0 r.2.2)⁻¹ := by
    intro T hT
    have e1 : nfr gT 14 0 v = evalW g0 r.2.2 * T * (evalW g0 r.2.2)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]; exact hT
    calc A = g * (g⁻¹ * A * g) * g⁻¹ := hAx
      _ = g * nfr gT 14 0 v * g⁻¹ := by rw [hx]
      _ = (g * evalW g0 r.2.2) * T * (g * evalW g0 r.2.2)⁻¹ := by rw [e1]; group
  rcases hspec with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, -, h1⟩
  · left
    calc A = g * (g⁻¹ * A * g) * g⁻¹ := hAx
      _ = g * (-1) * g⁻¹ := by rw [hx, h1]
      _ = -1 := by rw [mul_neg, mul_one, neg_mul, mul_inv_cancel]
  · right; left
    exact ⟨g * evalW g0 r.2.2, Subgroup.mul_mem _ hg hH, hconj W0 h1⟩
  · right; right
    exact ⟨g * evalW g0 r.2.2, Subgroup.mul_mem _ hg hH, hconj U0 h1⟩

/-- P14's `hcls`: the three classes of involutions of `R`, with `ρw = wMat`, `ρu = -wMat` -/
theorem hcls_of (ρw : GL (Fin 12) (ZMod 3)) (hρw : (ρw : Matrix (Fin 12) (Fin 12) (ZMod 3)) = wMat) :
    ∀ A ∈ rhoH0.range, orderOf A = 2 →
      (mfix A = 0 ∧ A = -1) ∨ (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * ρw * h⁻¹) ∨ mfix A = 8 := by
  intro A hA h2
  have hw : ρw = W0 := Units.ext (hρw.trans W0_val.symm)
  rcases inv_class hA h2 with h | ⟨h, hh, hAe⟩ | ⟨h, hh, hAe⟩
  · exact Or.inl ⟨by rw [h]; exact mfix_neg_one_z3, h⟩
  · refine Or.inr (Or.inl ⟨?_, h, hh, by rw [hw]; exact hAe⟩)
    rw [hAe, mfix_conj, mfix_W0]
  · refine Or.inr (Or.inr ?_)
    rw [hAe, mfix_conj, mfix_U0]

/-- P14's `hcls8`: the involutions with `mfix = 8` form one `R`-class, that of `ρu = -wMat` -/
theorem hcls8_of (ρu : GL (Fin 12) (ZMod 3)) (hρu : (ρu : Matrix (Fin 12) (Fin 12) (ZMod 3)) = -wMat) :
    ∀ A ∈ rhoH0.range, orderOf A = 2 → mfix A = 8 → ∃ h ∈ rhoH0.range, A = h * ρu * h⁻¹ := by
  intro A hA h2 h8
  have hu : ρu = U0 := Units.ext (hρu.trans U0_val.symm)
  rcases inv_class hA h2 with h | ⟨h, hh, hAe⟩ | ⟨h, hh, hAe⟩
  · rw [h, mfix_neg_one_z3] at h8; omega
  · rw [hAe, mfix_conj, mfix_W0] at h8; omega
  · exact ⟨h, hh, by rw [hu]; exact hAe⟩

end CFSG.LeanEval.Ore.M3B
