module

public import LeanEval.Ore.Lie.PSU.RankGauss.Su2Basic
public import LeanEval.Ore.Lie.PSU.Three.Field

/-!
# SU_n rank induction: rank-one commutators

Part of the Gauss-decomposition proof that every element of `SU_n(q)` is a commutator up to scalars (see `PSU.RankGaussCore`).  Main declarations: `Qu`, `comm_of_22`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix
open CFSG.LeanEval.Ore.SU3 (IsCommIn eg_generic exists_trace_zero_ne exists_regular)

variable {K : Type} [Field K] {σ : K →+* K}

/-- entries of an element of `SU_2` -/
theorem su2_entries (hσσ : ∀ x, σ (σ x) = x) {g : GL (Fin 2) K} (hg : g ∈ SUn σ 2) :
    σ ((g : Matrix (Fin 2) (Fin 2) K) 0 0) = (g : Matrix (Fin 2) (Fin 2) K) 0 0 ∧
    σ ((g : Matrix (Fin 2) (Fin 2) K) 1 1) = (g : Matrix (Fin 2) (Fin 2) K) 1 1 ∧
    σ ((g : Matrix (Fin 2) (Fin 2) K) 0 1) = -(g : Matrix (Fin 2) (Fin 2) K) 0 1 ∧
    σ ((g : Matrix (Fin 2) (Fin 2) K) 1 0) = -(g : Matrix (Fin 2) (Fin 2) K) 1 0 ∧
    (g : Matrix (Fin 2) (Fin 2) K) 0 0 * (g : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) K) 0 1 * (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
  obtain ⟨h1, h2⟩ := hg
  have hdet : (g : Matrix (Fin 2) (Fin 2) K) 0 0 * (g : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) K) 0 1 * (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
    rw [Matrix.det_fin_two] at h2; exact h2
  have e00 := congrFun (congrFun h1 0) 0
  have e01 := congrFun (congrFun h1 0) 1
  have e10 := congrFun (congrFun h1 1) 0
  have e11 := congrFun (congrFun h1 1) 1
  simp [adjN, Jn, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  refine ⟨?_, ?_, ?_, ?_, hdet⟩
  · linear_combination ((g : Matrix (Fin 2) (Fin 2) K) 0 0) * e01 - ((g : Matrix (Fin 2) (Fin 2) K) 0 1) * e00 - σ ((g : Matrix (Fin 2) (Fin 2) K) 0 0) * hdet
  · linear_combination ((g : Matrix (Fin 2) (Fin 2) K) 1 1) * e10 - ((g : Matrix (Fin 2) (Fin 2) K) 1 0) * e11 - σ ((g : Matrix (Fin 2) (Fin 2) K) 1 1) * hdet
  · linear_combination ((g : Matrix (Fin 2) (Fin 2) K) 0 0) * e11 - ((g : Matrix (Fin 2) (Fin 2) K) 0 1) * e10 - σ ((g : Matrix (Fin 2) (Fin 2) K) 0 1) * hdet
  · linear_combination ((g : Matrix (Fin 2) (Fin 2) K) 1 1) * e00 - ((g : Matrix (Fin 2) (Fin 2) K) 1 0) * e01 - σ ((g : Matrix (Fin 2) (Fin 2) K) 1 0) * hdet

/-- upper unitriangular unitary matrices -/
def Qu (σ : K →+* K) : Subgroup (GL (Fin 2) K) where
  carrier := {A | ∃ u, σ u = -u ∧ A = ugl u}
  one_mem' := ⟨0, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, by rw [map_add, hu, hv, neg_add], (ugl_mul u v).symm ▸ rfl⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨-u, by rw [map_neg, hu], ugl_inv u⟩

theorem Qu_le_Un : Qu σ ≤ Un σ 2 := by
  rintro _ ⟨u, hu, rfl⟩
  exact ugl_mem_Un hu

theorem dgl_inv_ugl_dgl (u s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    (dgl s t hs ht)⁻¹ * ugl u * dgl s t hs ht = ugl (u * t / s) := by
  apply Units.ext
  simp only [Units.val_mul, ugl_val, dgl_val, ugl_inv_val, dgl_inv_val, wgl_val, wgl_inv_val]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hs, ht] <;> field_simp

theorem ugl_conj_dgl (u s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    ugl u * dgl s t hs ht * (ugl u)⁻¹ = dgl s t hs ht * ugl (u * (t - s) / s) := by
  apply Units.ext
  simp only [Units.val_mul, ugl_val, dgl_val, ugl_inv_val, dgl_inv_val, wgl_val, wgl_inv_val]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hs, ht] <;> field_simp <;> try ring

theorem wgl_dgl_inv_wgl (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    wgl * (dgl s t hs ht)⁻¹ * wgl = dgl t⁻¹ s⁻¹ (inv_ne_zero ht) (inv_ne_zero hs) := by
  apply Units.ext
  simp only [Units.val_mul, ugl_val, dgl_val, ugl_inv_val, dgl_inv_val, wgl_val, wgl_inv_val]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hs, ht]

theorem Qu_conj (hσσ : ∀ x, σ (σ x) = x) (s t : K) (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : σ (t / s) = t / s) (hne : t / s ≠ 1) :
    ∀ y ∈ Qu σ, ∃ A ∈ Qu σ, A * dgl s t hs ht * A⁻¹ = dgl s t hs ht * y := by
  rintro _ ⟨v, hv, rfl⟩
  have hne' : t / s - 1 ≠ 0 := sub_ne_zero.2 hne
  refine ⟨ugl (v / (t / s - 1)), ⟨_, ?_, rfl⟩, ?_⟩
  · rw [map_div₀, map_sub, map_one, hr, hv, neg_div]
  · rw [ugl_conj_dgl]
    have hts : t - s ≠ 0 := by
      intro h; apply hne'; rw [show t / s - 1 = (t - s) / s by field_simp, h, zero_div]
    congr 2
    rw [show t / s - 1 = (t - s) / s by field_simp]
    field_simp

theorem comm_of_22 (hσσ : ∀ x, σ (σ x) = x) (s : K) (hs : s ≠ 0) (hs1 : s * σ s ≠ 1)
    (b c : K) (hb : σ b = -b) (hc : σ c = -c) :
    IsCommIn (Un σ 2) (ugl b * lgl c) := by
  have hs' : σ s ≠ 0 := (map_ne_zero σ).2 hs
  set t := (σ s)⁻¹ with ht
  have ht0 : t ≠ 0 := inv_ne_zero hs'
  have hr : σ (t / s) = t / s := by
    rw [map_div₀, ht, map_inv₀, hσσ]
    field_simp
  have hne : t / s ≠ 1 := by
    intro h
    rw [ht, div_eq_one_iff_eq hs] at h
    apply hs1
    have h2 := mul_inv_cancel₀ hs'
    rw [h] at h2
    rw [mul_comm]; exact h2
  have hr' : σ (s⁻¹ / t⁻¹) = s⁻¹ / t⁻¹ := by
    have : s⁻¹ / t⁻¹ = t / s := by field_simp
    rw [this]; exact hr
  have hne' : s⁻¹ / t⁻¹ ≠ 1 := by
    have : s⁻¹ / t⁻¹ = t / s := by field_simp
    rw [this]; exact hne
  have key := eg_generic (Un σ 2) (Qu σ) Qu_le_Un wgl (dgl s t hs ht0) _ wgl_mem_Un
    wgl_mul_self (dgl_mem_Un hσσ hs hs') rfl
    (by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨u * t / s, ?_, dgl_inv_ugl_dgl u s t hs ht0⟩
      rw [mul_div_assoc, map_mul, hr, hu, neg_mul, ← mul_div_assoc])
    (Qu_conj hσσ s t hs ht0 hr hne)
    (by
      rw [wgl_dgl_inv_wgl]
      exact Qu_conj hσσ _ _ _ _ hr' hne')
  have := key (ugl b) ⟨b, hb, rfl⟩ (ugl c) ⟨c, hc, rfl⟩
  rwa [wgl_ugl_wgl] at this

theorem exists_conj_22 (hσσ : ∀ x, σ (σ x) = x) (k : K) (hk0 : k ≠ 0) (hk : k + σ k = 0)
    {g : GL (Fin 2) K} (hg : g ∈ SUn σ 2) (hns : ¬ IsScalar g) :
    ∃ c ∈ Un σ 2, ((c * g * c⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by
  obtain ⟨ha, hd, hb, hc, hdet⟩ := su2_entries hσσ hg
  have hk' : σ k = -k := by linear_combination hk
  by_cases hb0 : (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0
  · by_cases hc0 : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    · -- diagonal case
      have had : (g : Matrix (Fin 2) (Fin 2) K) 0 0 - (g : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0 := by
        intro h
        apply hns
        refine ⟨(g : Matrix (Fin 2) (Fin 2) K) 0 0, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb0, hc0]
        linear_combination -h
      set u := ((g : Matrix (Fin 2) (Fin 2) K) 1 1 - 1) /
        (k * ((g : Matrix (Fin 2) (Fin 2) K) 0 0 - (g : Matrix (Fin 2) (Fin 2) K) 1 1)) with hu
      have hσu : σ u = -u := by
        rw [hu, map_div₀, map_sub, map_mul, map_sub, map_one, hd, hk', ha]
        simp only [neg_mul, div_neg]
      refine ⟨ugl u * lgl k, (Un σ 2).mul_mem (ugl_mem_Un hσu) (lgl_mem_Un hk'), ?_⟩
      rw [_root_.mul_inv_rev, ← mul_assoc]
      simp only [Units.val_mul, ugl_val, lgl_val, ugl_inv_val, lgl_inv_val]
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hb0, hc0]
      rw [hu]
      field_simp
      ring
    · set u := ((g : Matrix (Fin 2) (Fin 2) K) 1 1 - 1) / (g : Matrix (Fin 2) (Fin 2) K) 1 0 with hu
      have hσu : σ u = -u := by
        rw [hu, map_div₀, map_sub, map_one, hd, hc, div_neg]
      refine ⟨ugl u, ugl_mem_Un hσu, ?_⟩
      simp only [Units.val_mul, ugl_val, ugl_inv_val]
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [hu]; field_simp; ring
  · set v := (1 - (g : Matrix (Fin 2) (Fin 2) K) 1 1) / (g : Matrix (Fin 2) (Fin 2) K) 0 1 with hv
    have hσv : σ v = -v := by
      rw [hv, map_div₀, map_sub, map_one, hd, hb, div_neg]
    refine ⟨lgl v, lgl_mem_Un hσv, ?_⟩
    simp only [Units.val_mul, lgl_val, lgl_inv_val]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hv]; field_simp; ring

theorem comm_of_22' (hσσ : ∀ x, σ (σ x) = x) (s : K) (hs : s ≠ 0) (hs1 : s * σ s ≠ 1)
    {g : GL (Fin 2) K} (hg : g ∈ SUn σ 2) (h22 : (g : Matrix (Fin 2) (Fin 2) K) 1 1 = 1) :
    IsCommIn (Un σ 2) g := by
  obtain ⟨ha, hd, hb, hc', hdet⟩ := su2_entries hσσ hg
  have := comm_of_22 hσσ s hs hs1 _ _ hb hc'
  have e : g = ugl ((g : Matrix (Fin 2) (Fin 2) K) 0 1) * lgl ((g : Matrix (Fin 2) (Fin 2) K) 1 0) := by
    apply Units.ext
    rw [ugl_mul_lgl]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [h22] at hdet; linear_combination hdet
    · exact h22
  rwa [← e] at this

variable [Finite K] {q : ℕ}

theorem su2_main (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2)
    (hq : 3 ≤ q) {g : GL (Fin 2) K} (hg : g ∈ SUn σ 2) (hns : ¬ IsScalar g) :
    IsCommIn (Un σ 2) g := by
  obtain ⟨k, hk0, hk⟩ := exists_trace_zero_ne σ hσ hσσ hK hq
  obtain ⟨s, hs, hs1, -⟩ := exists_regular σ hσ hK hq
  obtain ⟨c, hc, h22⟩ := exists_conj_22 hσσ k hk0 hk hg hns
  have hg2 : c * g * c⁻¹ ∈ SUn σ 2 := Un_normalizes_SUn σ 2 hc hg
  have key := comm_of_22' hσσ s hs hs1 hg2 h22
  have h3 := key.conj ((Un σ 2).inv_mem hc)
  rwa [inv_inv, show c⁻¹ * (c * g * c⁻¹) * c = g by group] at h3

end CFSG.LeanEval.Ore.SUn
