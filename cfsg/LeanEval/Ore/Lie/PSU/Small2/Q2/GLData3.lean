module

public import LeanEval.Ore.Lie.PSU.Small2.Q2.S32
public import LeanEval.Ore.Lie.PSU.Small2.Q2.Fam2

/-!
# `glData_three_q2`: GL-level Levi data for `m = 3`, `q = 2`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q2

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.SUn.Cell

theorem exists_lam4 {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4) :
    ∃ lam : K, lam ^ 2 + lam + 1 = 0 ∧ (2 : K) = 0 ∧ ∀ x : K, x = 0 ∨ x = 1 ∨ x = lam ∨ x = lam + 1 := by
  haveI : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = Fintype.card F4 := by
    rw [← Nat.card_eq_fintype_card, hK, F4.card_F4]
  let e : K ≃+* F4 := FiniteField.ringEquivOfCardEq hc
  refine ⟨e.symm F4.w, ?_, ?_, ?_⟩
  · have h : F4.w ^ 2 + F4.w + 1 = 0 := by decide
    have := congrArg e.symm h
    simpa [map_add, map_pow] using this
  · have h : (2 : F4) = 0 := by decide
    have := congrArg e.symm h
    rw [map_ofNat, map_zero] at this
    exact this
  · intro x
    have h : ∀ y : F4, y = 0 ∨ y = 1 ∨ y = F4.w ∨ y = F4.w + 1 := by decide
    rcases h (e x) with h | h | h | h
    · left; exact e.injective (by rw [h, map_zero])
    · right; left; exact e.injective (by rw [h, map_one])
    · right; right; left; exact e.injective (by rw [h]; simp)
    · right; right; right; exact e.injective (by rw [h, map_add, map_one]; simp)

section nums

variable {K : Type*} [Field K]

theorem numerics_of_isCyc_f (h2 : (2 : K) = 0) {a : Matrix (Fin 3) (Fin 3) K}
    (h : IsCyc a (fPoly K)) : tr3 a = 1 ∧ c2m3 a = 0 ∧ det3 a = 1 := by
  have hc := h.1
  rw [charpoly_three, fPoly] at hc
  have c2 := congrArg (fun p => p.coeff 2) hc
  have c1 := congrArg (fun p => p.coeff 1) hc
  have c0 := congrArg (fun p => p.coeff 0) hc
  simp [coeff_X, coeff_one, coeff_X_pow, coeff_C_mul, coeff_C] at c2 c1 c0
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -c2 - h2
  · linear_combination c1
  · linear_combination -c0 - h2

theorem det3_add_smul (A : Matrix (Fin 3) (Fin 3) K) (s : K) :
    det3 (A + s • (1 : Matrix (Fin 3) (Fin 3) K)) = det3 A + s * c2m3 A + s ^ 2 * tr3 A + s ^ 3 := by
  simp [det3, c2m3, tr3, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

end nums

section detfix

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

theorem detfix3 (hσ : ∀ x, σ x = x ^ 2) (hK : Nat.card K = 4) {a : Matrix (Fin 3) (Fin 3) K}
    (h : IsCyc a (fPoly K)) : ∀ t : Kˣ, ∃ Z : Matrix (Fin 3) (Fin 3) K, Commute Z a ∧ IsUnit Z.det ∧
      σ (t * Z.det) = t * Z.det := by
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨lam, hl, h2, hall⟩ := exists_lam4 hK
  obtain ⟨htr, hc2, hdet⟩ := numerics_of_isCyc_f h2 h
  have hm : lam * (lam + 1) = 1 := by linear_combination hl - h2
  have hcomm : ∀ s : K, Commute (a + s • (1 : Matrix (Fin 3) (Fin 3) K)) a := fun s =>
    (Commute.refl a).add_left ((Commute.one_left a).smul_left s)
  intro t
  rcases hall (t : K) with ht | ht | ht | ht
  · exact absurd ht t.ne_zero
  · refine ⟨1, Commute.one_left a, by simp, ?_⟩
    simp [ht]
  · refine ⟨a + lam • 1, hcomm lam, ?_, ?_⟩
    · have hd : (a + lam • (1 : Matrix (Fin 3) (Fin 3) K)).det = lam + 1 := by
        rw [← det3_eq', det3_add_smul, htr, hc2, hdet]
        linear_combination lam * hl - lam * h2
      rw [hd]
      exact isUnit_iff_ne_zero.2 (fun h0 => by rw [h0, mul_zero] at hm; exact zero_ne_one hm)
    · have hd : (a + lam • (1 : Matrix (Fin 3) (Fin 3) K)).det = lam + 1 := by
        rw [← det3_eq', det3_add_smul, htr, hc2, hdet]
        linear_combination lam * hl - lam * h2
      rw [hd, ht, hm, map_one]
  · refine ⟨a + (lam + 1) • 1, hcomm (lam + 1), ?_, ?_⟩
    · have hd : (a + (lam + 1) • (1 : Matrix (Fin 3) (Fin 3) K)).det = lam := by
        rw [← det3_eq', det3_add_smul, htr, hc2, hdet]
        linear_combination (lam + 3) * hl
      rw [hd]
      exact isUnit_iff_ne_zero.2 (fun h0 => by rw [h0, zero_mul] at hm; exact zero_ne_one hm)
    · have hd : (a + (lam + 1) • (1 : Matrix (Fin 3) (Fin 3) K)).det = lam := by
        rw [← det3_eq', det3_add_smul, htr, hc2, hdet]
        linear_combination (lam + 3) * hl
      rw [hd, ht, mul_comm, hm, map_one]

end detfix

section main3

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

theorem fPoly_eq_pc3r (lam : K) : fPoly K = pc3r lam := rfl
theorem gPoly_eq_pc3 (lam : K) : gPoly K = pc3 lam := rfl

theorem inv_mul_cancel_of_det {B E : Matrix (Fin 3) (Fin 3) K} (hB : IsUnit B.det) :
    B⁻¹ * (B * E) = E := by
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB, Matrix.one_mul]

theorem sigma_fixed_one (hσ : ∀ x, σ x = x ^ 2) {d : K} (hd : IsUnit d) (hfix : σ d = d) : d = 1 := by
  have h1 : d ^ 2 = d := by rw [← hσ]; exact hfix
  have : d * (d - 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hd.ne_zero
  · exact sub_eq_zero.1 h

/-- **S3-2 / glData, `m = 3`, `q = 2`.** -/
theorem glData_three_q2 {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : q = 2) (l : GL (Fin 3) K)
    (hdet : (l : Matrix (Fin 3) (Fin 3) K).det = σ (l : Matrix (Fin 3) (Fin 3) K).det)
    (hnc : ∀ a : K, (l : Matrix (Fin 3) (Fin 3) K) ≠ a • 1) :
    GLData σ 3 (l : Matrix (Fin 3) (Fin 3) K) := by
  subst hq
  haveI : Fintype K := Fintype.ofFinite K
  have hK4 : Nat.card K = 4 := by rw [hK]; norm_num
  have hKf : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card]; exact hK4
  obtain ⟨lam, hl, h2, -⟩ := exists_lam4 hK4
  have hlu : IsUnit (l : Matrix (Fin 3) (Fin 3) K).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 l.isUnit
  have hdet1 : (l : Matrix (Fin 3) (Fin 3) K).det = 1 := sigma_fixed_one hσq hlu hdet.symm
  have hfr : frev (fPoly K) = gPoly K := frev_pc3r lam
  have hmap : (fPoly K).map σ = fPoly K := by simp [fPoly]
  have hure : UReg σ (fPoly K) := by
    unfold UReg
    rw [hmap, fPoly_eq_pc3r lam, frev_pc3r lam]
    exact (cop_c3_c3r lam hl h2).symm
  have hc0 : (fPoly K).coeff 0 = 1 := by simp [fPoly, coeff_X, coeff_one, coeff_X_pow]
  have hsig : σ ((fPoly K).coeff 0) = (fPoly K).coeff 0 := by rw [hc0, map_one]
  have hunit : ∀ {a : Matrix (Fin 3) (Fin 3) K}, IsCyc a (fPoly K) → IsUnit a.det := by
    intro a ha
    obtain ⟨-, -, hd⟩ := numerics_of_isCyc_f h2 ha
    rw [← det3_eq', hd]; exact isUnit_one
  by_cases hT : IsTransv (l : Matrix (Fin 3) (Fin 3) K)
  · refine Or.inr ?_
    obtain ⟨B, E, hBE, hB, hE⟩ := s3_transv hKf _ hT
    refine ⟨h2, B, fPoly K, hunit hB, hB, ?_, hure, hsig, detfix3 hσq hK4 hB⟩
    rw [hBE, inv_mul_cancel_of_det (hunit hB), hmap]; exact hE
  · refine Or.inl (Or.inl ?_)
    obtain ⟨B, E, hBE, hB, hE⟩ := s3_two hKf _ hdet1 hnc hT
    refine ⟨B, fPoly K, hunit hB, hB, ?_, hure, hsig, detfix3 hσq hK4 hB⟩
    rw [hBE, inv_mul_cancel_of_det (hunit hB), hfr]; exact hE

end main3

end CFSG.LeanEval.Ore.SUn.Small2.Q2
