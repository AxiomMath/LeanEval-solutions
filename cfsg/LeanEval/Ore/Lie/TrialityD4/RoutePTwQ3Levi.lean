module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Fpf
public import LeanEval.Ore.Lie.TrialityD4.RoutePTwTorus

/-!
# ³D₄(3) route P: `H = {det = ±1}` inside `Levi ⟨1⟩`

`z = tt₀(-1)` acts on `ρ₁(SL₂(K))` as conjugation by `g = diag(-1,1)` and `z² = 1`
(`z_conj`, `z_sq`).  For `M` (`det M = -1`, `A = gM`) and `N` (`det N = ±1`), with
`n = ρ₁(N)` resp. `z ρ₁(gN)`: `cM A · (n (cM A)⁻¹ n⁻¹) = ρ₁(M N M⁻¹ N⁻¹)` (`levi_comm`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4 CFSG.ClassicalInvolution.G2D4Models Matrix

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

local notation "gg" => (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K)

theorem gg_mul_gg : gg * gg = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem gg_det : (gg).det = -1 := by simp [det_fin_two]

/-- the SL element `g X` for `det X = -1` -/
@[expose] def gSL (X : Matrix (Fin 2) (Fin 2) K) (hX : X.det = -1) :
    Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨gg * X, by rw [det_mul, gg_det, hX]; ring⟩

theorem coe_SL_inv (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      (A : Matrix (Fin 2) (Fin 2) K)⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one])).symm

theorem gg_inv : (gg)⁻¹ = gg := Matrix.inv_eq_left_inv gg_mul_gg

/-- `z` acts on the short `SL₂` as conjugation by `g` -/
theorem z_conj (C : Matrix.SpecialLinearGroup (Fin 2) K) :
    ∃ C' : Matrix.SpecialLinearGroup (Fin 2) K, (C' : Matrix (Fin 2) (Fin 2) K) = gg * C * gg ∧
      tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ C * (tt hσ ⟨0, by decide⟩ (-1))⁻¹ =
        slShort σ hσ C' := by
  obtain ⟨s, hs, hconj⟩ := torus_conj_slShort hσ (twistedIncl_slLong_HSL hσ (-1))
  have c1 : d4.cartan (nd 2) (nd 0) = -1 := by decide
  have hs' : (s : K) = -1 := by rw [hs]; simp [c1]
  refine ⟨glConjSL (diagGL s) C, ?_, hconj C⟩
  rw [glConjSL_coe]
  have hD : ((diagGL s : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = gg := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CFSG.ClassicalInvolution.G2D4Models.diagGL, hs']
  have hD' : (((diagGL s)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = gg := by
    rw [← gg_inv, ← hD, Matrix.coe_units_inv]
  rw [hD, hD']

theorem z_sq : tt hσ ⟨0, by decide⟩ (-1) * tt hσ ⟨0, by decide⟩ (-1) = 1 := by
  change rho hσ ⟨0, by decide⟩ (HSL (-1)) * rho hσ ⟨0, by decide⟩ (HSL (-1)) = 1
  rw [← map_mul, ← HSL_mul', neg_one_mul, neg_neg, show HSL (1 : (Apar σ ⟨0, by decide⟩)ˣ) = 1 from
    Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [coe_HSL]), map_one]

theorem z_inv : (tt hσ ⟨0, by decide⟩ (-1))⁻¹ = tt hσ ⟨0, by decide⟩ (-1) :=
  inv_eq_of_mul_eq_one_right (z_sq hσ)

theorem gg_gg (X : Matrix (Fin 2) (Fin 2) K) : gg * (gg * X) = X := by
  rw [← Matrix.mul_assoc, gg_mul_gg, Matrix.one_mul]

theorem coe_gSL_inv (X : Matrix (Fin 2) (Fin 2) K) (hX : X.det = -1) :
    (((gSL X hX)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      X⁻¹ * gg := by
  rw [coe_SL_inv]
  change (gg * X)⁻¹ = _
  rw [Matrix.mul_inv_rev, gg_inv]

theorem comm1 {G : Type*} [Group G] {z a b c' : G} (h : z * (a * b * a⁻¹) * z⁻¹ = c') :
    (z * a) * (b * (z * a)⁻¹ * b⁻¹) = c' * b⁻¹ := by rw [← h]; group

theorem comm2 {G : Type*} [Group G] {z a b a' b' : G} (hz : z⁻¹ = z) (ha : z * a * z⁻¹ = a')
    (hb : z * b⁻¹ * z⁻¹ = b') :
    (z * a) * ((z * b) * (z * a)⁻¹ * (z * b)⁻¹) = a' * b * a⁻¹ * b' := by
  rw [← ha, ← hb]; simp only [_root_.mul_inv_rev, hz]; group

/-- **The `H`-commutator in the Levi.** -/
theorem levi_comm {M N : Matrix (Fin 2) (Fin 2) K} (hM : M.det = -1) (hN : N.det = 1 ∨ N.det = -1)
    {S : Matrix.SpecialLinearGroup (Fin 2) K}
    (hS : (S : Matrix (Fin 2) (Fin 2) K) = M * (N * M⁻¹ * N⁻¹)) :
    ∃ n ∈ Levi hσ ⟨1, by decide⟩,
      cM hσ (gSL M hM) * (n * (cM hσ (gSL M hM))⁻¹ * n⁻¹) = slShort σ hσ S := by
  have hzL : tt hσ ⟨0, by decide⟩ (-1) ∈ Levi hσ ⟨1, by decide⟩ :=
    tor_le_levi hσ _ (tt_mem_tor hσ _ _)
  have hρL : ∀ C, slShort σ hσ C ∈ Levi hσ ⟨1, by decide⟩ := fun C =>
    (le_sup_left : (rho hσ ⟨1, by decide⟩).range ≤ Levi hσ ⟨1, by decide⟩) ⟨C, rfl⟩
  have hAi := coe_gSL_inv M hM
  obtain ⟨A', hA'c, hA'⟩ := z_conj hσ (gSL M hM)
  rcases hN with hN | hN
  · let B : Matrix.SpecialLinearGroup (Fin 2) K := ⟨N, hN⟩
    obtain ⟨C', hC'c, hC'⟩ := z_conj hσ (gSL M hM * B * (gSL M hM)⁻¹)
    refine ⟨slShort σ hσ B, hρL B, ?_⟩
    have h1 := comm1 (z := tt hσ ⟨0, by decide⟩ (-1)) (a := slShort σ hσ (gSL M hM))
      (b := slShort σ hσ B) (c' := slShort σ hσ C')
      (by rw [← map_inv, ← map_mul, ← map_mul]; exact hC')
    refine h1.trans ?_
    rw [← map_inv, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, hC'c, coe_SL_inv, hS]
    simp only [Matrix.SpecialLinearGroup.coe_mul, hAi]
    change gg * ((gg * M) * N * (M⁻¹ * gg)) * gg * N⁻¹ = _
    simp only [Matrix.mul_assoc, gg_gg, gg_mul_gg, Matrix.mul_one]
  · obtain ⟨B', hB'c, hB'⟩ := z_conj hσ (gSL N hN)⁻¹
    refine ⟨tt hσ ⟨0, by decide⟩ (-1) * slShort σ hσ (gSL N hN),
      mul_mem hzL (hρL _), ?_⟩
    have h2 := comm2 (z := tt hσ ⟨0, by decide⟩ (-1)) (a := slShort σ hσ (gSL M hM))
      (b := slShort σ hσ (gSL N hN)) (b' := slShort σ hσ B') (z_inv hσ) hA'
      (by rw [← map_inv]; exact hB')
    refine h2.trans ?_
    rw [← map_inv, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, hA'c, hB'c, hAi, coe_gSL_inv, hS]
    change gg * (gg * M) * gg * (gg * N) * (M⁻¹ * gg) * (gg * (N⁻¹ * gg) * gg) = _
    simp only [Matrix.mul_assoc, gg_gg, gg_mul_gg, Matrix.mul_one]

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
