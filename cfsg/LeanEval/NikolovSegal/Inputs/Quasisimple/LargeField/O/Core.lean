module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.Scal
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.CoverUtil

/-!
# Blocks of the assembly as `CoverSet`s (node `om_lf_core`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `u ↦ ℓ σ(u) ℓ⁻¹` as an automorphism of `GL`. -/
@[expose] def omAut (ℓ : GL (OI m κ) K) (σ : K ≃+* K) : MulAut (GL (OI m κ) K) :=
  MulAut.conj ℓ * omMap σ

theorem omAut_apply (ℓ : GL (OI m κ) K) (σ : K ≃+* K) (x : GL (OI m κ) K) :
    omAut ℓ σ x = omTw ℓ σ x := rfl

theorem omAut_mul (c ℓ : GL (OI m κ) K) (σ : K ≃+* K) :
    omAut (c * ℓ) σ = MulAut.conj c * omAut ℓ σ := by
  ext x
  simp [omAut, MulAut.mul_apply, MulAut.conj_apply, mul_assoc]

theorem levGL_blockdiag (a b : Fin m → Kˣ) (H : GL κ K) {i j : OI m κ} (h : rk i ≠ rk j) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) i j = 0 := by
  rcases i with (i | k) | i <;> rcases j with (j | l) | j <;> simp [rk] at h <;>
    simp [levGL_val, Matrix.fromBlocks]

theorem dscal_mem_Lg (M₀ : Matrix κ κ K) (lam : Kˣ) : dscal m κ lam ∈ Lg m M₀ := by
  refine ⟨⟨dscal_mem_OG M₀ lam, ?_⟩, ?_⟩
  · intro i j hij
    exact levGL_blockdiag _ _ _ (by omega)
  · intro i j hij
    exact levGL_blockdiag _ _ _ (by
      have := rk_le_two i; have := rk_le_two j; simp only [rkd] at hij; omega)

theorem stdLev_eq_dscal (κ' δ ν : Kˣ) (H : GL κ K) :
    stdLev (m := m) κ' 1 δ ν H = dscal m κ (κ' ^ 2) * stdLev (m := m) 1 1 δ ν H := by
  unfold stdLev dscal
  rw [levGL_mul]
  congr 1
  · funext j; simp
  · funext j; simp [mul_assoc]
  · simp

/-- `R⁺` is covered, with corrections in `Ω`. -/
theorem om_coverRp_CS (κ : Type) [Fintype κ] [DecidableEq κ] : ∃ K₀ L : ℕ,
    ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (m : ℕ) (M₀ : Matrix κ κ K)
    (σ : Fin L → (K ≃+* K)) (δ ν : Fin L → Kˣ) (H : Fin L → GL κ K),
    (∀ i (u : GL (OI m κ) K), u ∈ Rp m M₀ → omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i) u ∈
        Rp m M₀) →
    ∃ c : Fin L → GL (OI m κ) K, (∀ i, c i ∈ OmG m M₀) ∧
      CoverSet (Rp m M₀ : Set (GL (OI m κ) K)) (Rp m M₀ : Set (GL (OI m κ) K))
        (fun i => MulAut.conj (c i) * omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i)) := by
  obtain ⟨K₀, L, h⟩ := om_coverRp κ
  refine ⟨K₀, L, fun K _ _ hK m M₀ σ δ ν H hsim => ?_⟩
  have hpres : ∀ i (κ' : Kˣ) (u : GL (OI m κ) K), u ∈ Rp m M₀ →
      omTw (stdLev κ' ((fun _ => (1 : Kˣ)) i) (δ i) (ν i) (H i)) (σ i) u ∈ Rp m M₀ := by
    intro i κ' u hu
    show omAut (stdLev κ' 1 (δ i) (ν i) (H i)) (σ i) u ∈ Rp m M₀
    rw [stdLev_eq_dscal, omAut_mul]
    exact Lg_conj_Rp M₀ (dscal_mem_Lg M₀ _) (hsim i u hu)
  obtain ⟨κs, hcov⟩ := h K hK m M₀ σ (fun _ => 1) δ ν H hpres
  refine ⟨fun i => dscal m κ ((κs i) ^ 2), fun i => dscal_sq_mem_OmG M₀ _, ?_⟩
  intro g hg
  obtain ⟨x, hxR, hx⟩ := hcov g hg
  refine ⟨x, fun i => hxR i, ?_⟩
  rw [hx]
  congr 1
  funext i
  change _ = (x i)⁻¹ * ((MulAut.conj (dscal m κ ((κs i) ^ 2)) *
    omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i) : MulAut (GL (OI m κ) K)) (x i))
  rw [← omAut_mul, ← stdLev_eq_dscal]
  rfl

theorem stdA_inv (δ : Kˣ) (j : Fin m) : stdA δ⁻¹ j = (stdA δ j)⁻¹ := by
  unfold stdA; split_ifs <;> simp

theorem stdLevM_eq_dscal (κ' δ ν : Kˣ) (H : GL κ K) :
    stdLevM (m := m) κ' ν δ⁻¹ ν H = dscal m κ ((κ'⁻¹) ^ 2) * stdLev (m := m) 1 1 δ ν H := by
  unfold stdLevM stdLev dscal
  rw [wG_conj_lev, levGL_mul]
  congr 1
  · funext j
    simp only [stdA_inv]
    apply Units.ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_one]
    field_simp
  · funext j
    simp only [stdA_inv]
    apply Units.ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_one]
    field_simp
  · simp

/-- `R⁻` is covered, with corrections in `Ω`. -/
theorem om_coverRm_CS (κ : Type) [Fintype κ] [DecidableEq κ] : ∃ K₀ L : ℕ,
    ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (m : ℕ) (M₀ : Matrix κ κ K)
    (σ : Fin L → (K ≃+* K)) (δ ν : Fin L → Kˣ) (H : Fin L → GL κ K),
    (∀ i (u : GL (OI m κ) K), u ∈ Rm m M₀ → omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i) u ∈
        Rm m M₀) →
    ∃ c : Fin L → GL (OI m κ) K, (∀ i, c i ∈ OmG m M₀) ∧
      CoverSet (Rm m M₀ : Set (GL (OI m κ) K)) (Rm m M₀ : Set (GL (OI m κ) K))
        (fun i => MulAut.conj (c i) * omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i)) := by
  obtain ⟨K₀, L, h⟩ := om_coverRm κ
  refine ⟨K₀, L, fun K _ _ hK m M₀ σ δ ν H hsim => ?_⟩
  have hpres : ∀ i (κ' : Kˣ) (u : GL (OI m κ) K), u ∈ Rm m M₀ →
      omTw (stdLevM κ' (ν i) ((δ i)⁻¹) (ν i) (H i)) (σ i) u ∈ Rm m M₀ := by
    intro i κ' u hu
    show omAut (stdLevM κ' (ν i) ((δ i)⁻¹) (ν i) (H i)) (σ i) u ∈ Rm m M₀
    rw [stdLevM_eq_dscal, omAut_mul]
    exact Lg_conj_Rm M₀ (dscal_mem_Lg M₀ _) (hsim i u hu)
  obtain ⟨κs, hcov⟩ := h K hK m M₀ σ ν (fun i => (δ i)⁻¹) ν H hpres
  refine ⟨fun i => dscal m κ (((κs i)⁻¹) ^ 2), fun i => dscal_sq_mem_OmG M₀ _, ?_⟩
  intro g hg
  obtain ⟨x, hxR, hx⟩ := hcov g hg
  refine ⟨x, fun i => hxR i, ?_⟩
  rw [hx]
  congr 1
  funext i
  change _ = (x i)⁻¹ * ((MulAut.conj (dscal m κ (((κs i)⁻¹) ^ 2)) *
    omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i) : MulAut (GL (OI m κ) K)) (x i))
  rw [← omAut_mul, ← stdLevM_eq_dscal]
  rfl

/-- The Levi `d(SL_m)` is covered, with corrections in `Ω`. -/
theorem om_coverLevi_CS : ∃ K₀ L : ℕ, ∀ (m : ℕ), 3 ≤ m → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (K : Type) [Field K] [Finite K], K₀ < Nat.card K → ∀ (M₀ : Matrix κ κ K)
    (σ : Fin L → (K ≃+* K)) (δ ν : Fin L → Kˣ) (H : Fin L → GL κ K),
    ∃ c : Fin L → GL (OI m κ) K, (∀ i, c i ∈ OmG m M₀) ∧
      CoverSet (Set.range (dSL m κ K) : Set (GL (OI m κ) K)) (Set.range (dSL m κ K) : Set (GL (OI m
          κ) K))
        (fun i => MulAut.conj (c i) * omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i)) := by
  obtain ⟨K₀, L, h⟩ := om_coverLevi
  refine ⟨K₀, L, fun m hm κ _ _ K _ _ hK M₀ σ δ ν H => ?_⟩
  obtain ⟨c, hc⟩ := h m hm κ K hK σ δ ν H
  refine ⟨fun i => dSL m κ K (c i), fun i => dSL_mem_OmG M₀ hm _, ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨x, hx⟩ := hc a
  refine ⟨fun i => dSL m κ K (x i), fun i => ⟨x i, rfl⟩, ?_⟩
  rw [hx]
  congr 1
  funext i
  change _ = (dSL m κ K (x i))⁻¹ * ((MulAut.conj (dSL m κ K (c i)) *
    omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i) : MulAut (GL (OI m κ) K)) (dSL m κ K (x i)))
  rw [← omAut_mul]
  rfl

theorem levinv_blockdiag (a b : Fin m → Kˣ) (H : GL κ K) {i j : OI m κ} (h : rk i ≠ rk j) :
    ((levGL a b H)⁻¹ : GL (OI m κ) K).val i j = 0 := by
  rw [levGL_inv_val]
  rcases i with (i | k) | i <;> rcases j with (j | l) | j <;> simp [rk] at h <;>
    simp [Matrix.fromBlocks]

theorem omMap_uniGL (σ : K ≃+* K) (b : OI m κ → ℕ) {u : GL (OI m κ) K} (hu : u ∈ uniGL b) :
    omMap σ u ∈ uniGL b := by
  intro i j hij
  rw [coe_omMap, Matrix.map_apply, hu i j hij]
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply, h]

/-- A block-diagonal semilinear similarity preserves `R⁺` and `R⁻`. -/
theorem levGL_pres_Rp (M₀ : Matrix κ κ K) (a b : Fin m → Kˣ) (H : GL κ K) (σ : K ≃+* K)
    (hOG : ∀ x ∈ OG m M₀, omAut (levGL a b H) σ x ∈ OG m M₀) {u : GL (OI m κ) K}
    (hu : u ∈ Rp m M₀) : omAut (levGL a b H) σ u ∈ Rp m M₀ := by
  refine ⟨hOG u hu.1, ?_⟩
  have := conj_uniGL (K := K) rk (l := levGL a b H) (u := omMap σ u)
    (fun i j h => levGL_blockdiag a b H h) (fun i j h => levinv_blockdiag a b H h)
    (omMap_uniGL σ rk hu.2)
  exact this

theorem levGL_pres_Rm (M₀ : Matrix κ κ K) (a b : Fin m → Kˣ) (H : GL κ K) (σ : K ≃+* K)
    (hOG : ∀ x ∈ OG m M₀, omAut (levGL a b H) σ x ∈ OG m M₀) {u : GL (OI m κ) K}
    (hu : u ∈ Rm m M₀) : omAut (levGL a b H) σ u ∈ Rm m M₀ := by
  refine ⟨hOG u hu.1, ?_⟩
  have := conj_uniGL (K := K) rkd (l := levGL a b H) (u := omMap σ u)
    (fun i j h => levGL_blockdiag a b H (by
      simp only [rkd] at h; have := rk_le_two i; have := rk_le_two j; omega))
    (fun i j h => levinv_blockdiag a b H (by
      simp only [rkd] at h; have := rk_le_two i; have := rk_le_two j; omega))
    (omMap_uniGL σ rkd hu.2)
  exact this

end NikolovSegal.Quasisimple.LargeField.O
