module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3FuseW

/-!
# ³D₄(3): the degenerate-core data `CoverDatum hσ (-1)` and `CoverDatum hσ (uSL 1)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4 CFSG.ClassicalInvolution.G2D4Models Matrix

variable {K : Type} [Field K] {σ : K →+* K} {hσ : ∀ c, σ (σ (σ c)) = c}

local notation "gg" => (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K)

theorem charP_three [Finite K] (hcard : Nat.card K = 27) : CharP K 3 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI := hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hpn, hc⟩ := FiniteField.card K p
  have h27 : p ^ (n : ℕ) = 3 ^ 3 := by rw [← hc, ← Nat.card_eq_fintype_card, hcard]; norm_num
  have hdvd : p ∣ 3 ^ 3 := by rw [← h27]; exact dvd_pow_self p n.ne_zero
  have : p ∣ 3 := (Nat.Prime.dvd_of_dvd_pow hpn hdvd)
  have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpn Nat.prime_three).1 this
  subst this; exact hp

theorem three_eq' [CharP K 3] : (3 : K) = 0 := by
  have := CharP.cast_eq_zero K 3; simpa using this

theorem neg_one_nonsq [Finite K] (hcard : Nat.card K = 27) : ¬ IsSquare (-1 : K) := by
  haveI : Fintype K := Fintype.ofFinite K
  rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card, hcard]
  norm_num

theorem two_ne' [CharP K 3] : (2 : K) ≠ 0 := by
  intro h
  have := three_eq' (K := K)
  have h1 : (1 : K) = 0 := by linear_combination this - h
  exact one_ne_zero h1

theorem hdet_c1 [CharP K 3] : (!![-1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) K).det = -1 := by
  rw [det_fin_two_of]; linear_combination three_eq' (K := K)

theorem hdet_d1 [CharP K 3] : (!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) K).det = -1 := by
  rw [det_fin_two_of]; linear_combination three_eq' (K := K)

theorem hdet_c2 [CharP K 3] : (!![0, 1; 1, -1] : Matrix (Fin 2) (Fin 2) K).det = -1 := by
  rw [det_fin_two_of]; ring

theorem hdet_d2 [CharP K 3] : (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) K).det = -1 := by
  rw [det_fin_two_of]; linear_combination three_eq' (K := K)

theorem cM_mul_cM (A B : Matrix.SpecialLinearGroup (Fin 2) K) :
    ∃ C' : Matrix.SpecialLinearGroup (Fin 2) K,
      (C' : Matrix (Fin 2) (Fin 2) K) = gg * (A : Matrix (Fin 2) (Fin 2) K) * gg ∧
      cM hσ A * cM hσ B = rho hσ ⟨1, by decide⟩ (C' * B) := by
  obtain ⟨C', hC'c, hC'⟩ := z_conj hσ A
  refine ⟨C', hC'c, ?_⟩
  have hzi := z_inv hσ
  unfold cM
  change tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ A * (tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ B) =
    slShort σ hσ (C' * B)
  rw [map_mul, ← hC', hzi]
  calc tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ A * (tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ B)
      = (tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ A * tt hσ ⟨0, by decide⟩ (-1)) * slShort σ hσ B := by group
    _ = _ := by rw [← hzi]

/-- **A datum from a pair of outer Levi elements and an explicit conjugator.** -/
theorem datum_mk [Finite K] (hneg : ¬ IsSquare (-1 : K)) (h2 : (2 : K) ≠ 0)
    {S : Matrix.SpecialLinearGroup (Fin 2) K} {Mc Md : Matrix (Fin 2) (Fin 2) K}
    (hMc : Mc.det = -1) (hMd : Md.det = -1) (hFc : Q3FpfM σ Mc) (hFd : Q3FpfM σ Md)
    {n : twistedGroup σ}
    (hprod : rho hσ ⟨1, by decide⟩ S = cM hσ (gSL Mc hMc) * cM hσ (gSL Md hMd))
    (hconj : n * (cM hσ (gSL Mc hMc))⁻¹ * n⁻¹ = cM hσ (gSL Md hMd)) : CoverDatum hσ S := by
  have hL : ∀ (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det = -1),
      cM hσ (gSL M hM) ∈ Levi hσ ⟨1, by decide⟩ := fun M hM =>
    mul_mem (tor_le_levi hσ _ (tt_mem_tor hσ _ _))
      ((le_sup_left : (rho hσ ⟨1, by decide⟩).range ≤ Levi hσ ⟨1, by decide⟩) ⟨_, rfl⟩)
  exact ⟨cM hσ (gSL Mc hMc), cM hσ (gSL Md hMd), n, hL _ hMc, hL _ hMd, hprod,
    (q3_fpf hσ hneg h2 hMc hFc rfl).2, (q3_fpf hσ hneg h2 hMd hFd rfl).1, hconj⟩

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
