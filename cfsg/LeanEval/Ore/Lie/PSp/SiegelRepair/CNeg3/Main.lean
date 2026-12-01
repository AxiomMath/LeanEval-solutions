module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Core
public import LeanEval.Ore.Lie.PSp.SiegelRepair.NF

/-!
# `repair_C_neg_three`, pieces (i) and (ii): the common reduction
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

namespace CNeg3

variable {K : Type} [Field K]

theorem core_all [Finite K] (g : GL (Fin 3 ⊕ Fin 3) K) (hg : g ∈ StatedSp 3 K)
    (k0 : StatedSp 3 K) (C B : Matrix (Fin 3) (Fin 3) K) (A : GL (Fin 3) K)
    (hform : ((((k0 : StatedSp 3 K) : GL (Fin 3 ⊕ Fin 3) K) * g *
        ((k0 : StatedSp 3 K) : GL (Fin 3 ⊕ Fin 3) K)⁻¹ : GL (Fin 3 ⊕ Fin 3) K) :
        Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K) = spLow C * spLev A * spUp B)
    (hCs : Cᵀ = C) (hq : Nat.card K = 3) (i : Fin 3)
    (R : Matrix (Fin 3) (Fin 3) K) (hR : IsUnit R.det)
    (hA1 : R⁻¹ * (A : Matrix (Fin 3) (Fin 3) K) * R = mk (Classical.choose (exists_psi hq)) (Az i))
    (hentry : ∃ r s : Fin 3, (r ≠ i ∨ s ≠ i) ∧ (Rᵀ * C * R) r s ≠ 0) : SiegelCell 3 K g := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hcases with rfl | rfl | rfl
  · exact core_gen g hg k0 C B A hform hCs hq 0 R hR hA1
      (fun a b c d e f h => fin_check_0 a b c d e f (cond_0 a b c d e f h)) hentry
  · exact core_gen g hg k0 C B A hform hCs hq 1 R hR hA1
      (fun a b c d e f h => fin_check_1 a b c d e f (cond_1 a b c d e f h)) hentry
  · exact core_gen g hg k0 C B A hform hCs hq 2 R hR hA1
      (fun a b c d e f h => fin_check_2 a b c d e f (cond_2 a b c d e f h)) hentry

theorem front [Finite K] (g : GL (Fin 3 ⊕ Fin 3) K) (hg : g ∈ StatedSp 3 K)
    (k0 : StatedSp 3 K) (C B : Matrix (Fin 3) (Fin 3) K) (A : GL (Fin 3) K)
    (hform : ((((k0 : StatedSp 3 K) : GL (Fin 3 ⊕ Fin 3) K) * g *
        ((k0 : StatedSp 3 K) : GL (Fin 3 ⊕ Fin 3) K)⁻¹ : GL (Fin 3 ⊕ Fin 3) K) :
        Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K) = spLow C * spLev A * spUp B)
    (hCs : Cᵀ = C) (hdet : (A : Matrix (Fin 3) (Fin 3) K).det = 1) (hq : Nat.card K = 3)
    (hA : ∀ c : K, (A : Matrix (Fin 3) (Fin 3) K) ≠ c • 1)
    (u v : Fin 3 → K) (huv : vecMulVec u v = (A : Matrix (Fin 3) (Fin 3) K) + 1)
    (hent : ∀ (i : Fin 3) (R : Matrix (Fin 3) (Fin 3) K), IsUnit R.det →
      R *ᵥ Pi.single i 1 = u → v ᵥ* R = (2 : K) • Pi.single i 1 →
      ∃ r s : Fin 3, (r ≠ i ∨ s ≠ i) ∧ (Rᵀ * C * R) r s ≠ 0) : SiegelCell 3 K g := by
  obtain ⟨h3, h2⟩ := three_zero_two_ne (K := K) hq
  have hK2 : (2 : K) = -1 := by linear_combination h3
  have hAeq : (A : Matrix (Fin 3) (Fin 3) K) = (-1 : K) • 1 + vecMulVec u v := by
    rw [huv]; module
  have hu : u ≠ 0 := by
    rintro rfl; apply hA (-1); rw [hAeq]; simp
  have hv : v ≠ 0 := by
    rintro rfl; apply hA (-1); rw [hAeq]; simp
  have hvu : v ⬝ᵥ u = 2 := by
    have hd : (A : Matrix (Fin 3) (Fin 3) K) = (-1 : K) • (1 + vecMulVec (-u) v) := by
      rw [hAeq, smul_add, Matrix.neg_vecMulVec]; module
    have := hdet
    rw [hd, Matrix.det_smul, det_one_add_vecMulVec'] at this
    simp only [Fintype.card_fin, dotProduct_neg] at this
    linear_combination this
  have hvu0 : v ⬝ᵥ u ≠ 0 := by rw [hvu]; exact h2
  obtain ⟨i, R, hR, hRe, hvR⟩ := nf_ne u v hu hv hvu0
  rw [hvu] at hvR
  refine core_all g hg k0 C B A hform hCs hq i R hR ?_ (hent i R hR hRe hvR)
  rw [conj_normal hR hAeq hRe hvR, vecMulVec_smul, ← Eu_eq_vecMulVec]
  obtain ⟨hinj, hsurj⟩ := Classical.choose_spec (exists_psi hq)
  set ψ := Classical.choose (exists_psi hq)
  have hψ2 : ψ 2 = -1 := by
    have : (2 : ZMod 3) = -1 := by decide
    rw [this]
    have h1 := map_neg ψ (1 : ZMod 3)
    rwa [map_one] at h1
  ext r s
  fin_cases i <;> fin_cases r <;> fin_cases s <;>
    simp [mk, Az, Eu_apply, Matrix.one_apply, hψ2, hK2] <;> linear_combination (-1 : K) * h3

lemma isUnit_transpose {R : Matrix (Fin 3) (Fin 3) K} (hR : IsUnit R.det) : IsUnit Rᵀ.det := by
  rwa [Matrix.det_transpose]

lemma mulVec_injective_of_isUnit_det {M : Matrix (Fin 3) (Fin 3) K} (hM : IsUnit M.det)
    {x y : Fin 3 → K} (h : M *ᵥ x = M *ᵥ y) : x = y := by
  have i1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hM
  have := congrArg (fun z => M⁻¹ *ᵥ z) h
  simpa [Matrix.mulVec_mulVec, i1] using this

/-- if all entries of `RᵀCR` off `(i,i)` vanish then `C = l c cᵀ`. -/
lemma rank1_of_zero {C : Matrix (Fin 3) (Fin 3) K} {R : Matrix (Fin 3) (Fin 3) K} (hR : IsUnit R.det)
    (i : Fin 3) (hall : ∀ r s : Fin 3, (r ≠ i ∨ s ≠ i) → (Rᵀ * C * R) r s = 0) :
    ∃ (c : Fin 3 → K) (l : K), C = l • vecMulVec c c := by
  have i1 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR
  have i2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR
  obtain ⟨l, hl⟩ : ∃ l, l = (Rᵀ * C * R) i i := ⟨_, rfl⟩
  have h1 : Rᵀ * C * R = l • vecMulVec (Pi.single i 1) (Pi.single i 1) := by
    ext r s
    by_cases hr : r = i
    · by_cases hs : s = i
      · subst hr; subst hs; simp [vecMulVec_apply, hl]
      · rw [hall r s (Or.inr hs)]; simp [vecMulVec_apply, Pi.single_apply, hs]
    · rw [hall r s (Or.inl hr)]; simp [vecMulVec_apply, Pi.single_apply, hr]
  have h2 : C = (R⁻¹)ᵀ * (Rᵀ * C * R) * R⁻¹ := by
    have t1 : (R⁻¹)ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, i2, Matrix.transpose_one]
    calc C = ((R⁻¹)ᵀ * Rᵀ) * C * (R * R⁻¹) := by rw [t1, i2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨(R⁻¹)ᵀ *ᵥ Pi.single i 1, l, ?_⟩
  calc C = (R⁻¹)ᵀ * (Rᵀ * C * R) * R⁻¹ := h2
    _ = (R⁻¹)ᵀ * (l • vecMulVec (Pi.single i 1) (Pi.single i 1)) * R⁻¹ := by rw [← h1]
    _ = l • vecMulVec ((R⁻¹)ᵀ *ᵥ Pi.single i 1) ((R⁻¹)ᵀ *ᵥ Pi.single i 1) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        Matrix.mulVec_transpose]

end CNeg3

end CFSG.LeanEval.Ore
