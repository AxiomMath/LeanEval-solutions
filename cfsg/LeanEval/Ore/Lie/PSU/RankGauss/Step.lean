module

public import LeanEval.Ore.Lie.PSU.RankGauss.Lam

/-!
# SU_n rank induction: Levi step

Part of the Gauss-decomposition proof that every element of `SU_n(q)` is a commutator up to scalars (see `PSU.RankGaussCore`).  Main declarations: `levi_step`, `det_norm_one`, `scalar_data`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] [Finite K] {q : ℕ} (σ : K →+* K)
  (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2)

theorem det_Jn_ne_zero {k : ℕ} : (Jn k : Matrix (Fin k) (Fin k) K).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (Jn_mul_self (k := k) (K := K))
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

include hσσ in
theorem det_norm_one {k : ℕ} {a : GL (Fin k) K} (ha : a ∈ Un σ k) :
    (a : Matrix (Fin k) (Fin k) K).det * σ ((a : Matrix (Fin k) (Fin k) K).det) = 1 := by
  have h : adjN σ (a : Matrix (Fin k) (Fin k) K) * Jn k * (a : Matrix (Fin k) (Fin k) K) = Jn k := ha
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul] at h2
  have h3 : (adjN σ (a : Matrix (Fin k) (Fin k) K)).det = σ (a : Matrix (Fin k) (Fin k) K).det := by
    unfold adjN
    rw [Matrix.det_transpose]
    exact (RingHom.map_det σ (a : Matrix (Fin k) (Fin k) K)).symm
  rw [h3] at h2
  have hJ := det_Jn_ne_zero (k := k) (K := K)
  have : (σ (a : Matrix (Fin k) (Fin k) K).det * (a : Matrix (Fin k) (Fin k) K).det) *
      (Jn k : Matrix (Fin k) (Fin k) K).det = 1 * (Jn k : Matrix (Fin k) (Fin k) K).det := by
    rw [one_mul]; linear_combination h2
  have := mul_right_cancel₀ hJ this
  rw [mul_comm]; exact this

theorem scalar_data {k : ℕ} (hk : 1 ≤ k) {M : GL (Fin k) K} (hM : M ∈ SUn σ k) {μ : K}
    (hμ : (M : Matrix (Fin k) (Fin k) K) = μ • (1 : Matrix (Fin k) (Fin k) K)) :
    μ * σ μ = 1 ∧ μ ^ k = 1 := by
  refine ⟨?_, ?_⟩
  · have h : adjN σ (M : Matrix (Fin k) (Fin k) K) * Jn k * (M : Matrix (Fin k) (Fin k) K) = Jn k := hM.1
    rw [hμ] at h
    have hadj : adjN σ (μ • (1 : Matrix (Fin k) (Fin k) K)) = σ μ • (1 : Matrix (Fin k) (Fin k) K) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [adjN, Matrix.one_apply, Matrix.transpose_apply]
      · have hji : ¬ j = i := fun h => hij h.symm
        simp [adjN, Matrix.one_apply, hij, hji, Matrix.transpose_apply]
    rw [hadj, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at h
    have h0 := congrFun (congrFun h ⟨0, by omega⟩) ⟨k - 1, by omega⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Jn, Matrix.of_apply] at h0
    have hk1 : (0 : ℕ) + (k - 1) + 1 = k := by omega
    simp only [hk1] at h0
    simpa [mul_comm] using h0
  · have h := hM.2
    rw [hμ, Matrix.det_smul, Matrix.det_one] at h
    simpa using h

include hσ hσσ hK in
theorem levi_step {k : ℕ} (hk : 1 ≤ k) (hq : 2 * k + 4 ≤ q)
    (hrec : ∀ M ∈ SUn σ k, ¬ IsScalar M → ∃ a ∈ Un σ k, ∃ b ∈ Un σ k, a * b * a⁻¹ * b⁻¹ = M)
    (hscal : ∀ μ : K, μ * σ μ = 1 → μ ^ k = 1 → ∃ a ∈ Un σ k, ∃ b ∈ Un σ k,
      ((a * b * a⁻¹ * b⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) = μ • (1 : Matrix (Fin k) (Fin k) K))
    {g : GL (Fin (k + 2)) K} (hg : g ∈ SUn σ (k + 2))
    (h33 : (g : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (Fin.last (k + 1)) (Fin.last (k + 1)) = 1) :
    IsCommIn (SUn σ (k + 2)) g := by
  have hΦ : Φ K k g ∈ SUI σ k := (Φ_mem_SUI k g).2 hg
  have h33I : ((Φ K k g : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) (.inr (.inr ())) = 1 := h33
  obtain ⟨M, hM, x, hx, z, hz, hgd⟩ := levi_decomp hσσ hΦ h33I
  -- a commutator decomposition of `M`
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ Un σ k, ∃ b ∈ Un σ k, a * b * a⁻¹ * b⁻¹ = M := by
    by_cases hMs : IsScalar M
    · obtain ⟨μ, hμ⟩ := hMs
      obtain ⟨h1, h2⟩ := scalar_data σ hk hM hμ
      obtain ⟨a, ha, b, hb, hab⟩ := hscal μ h1 h2
      exact ⟨a, ha, b, hb, Units.ext (by rw [hab, hμ])⟩
    · exact hrec M hM hMs
  have hdet : ∀ c : GL (Fin k) K, c ∈ Un σ k →
      (c : Matrix (Fin k) (Fin k) K).det * σ (c : Matrix (Fin k) (Fin k) K).det = 1 :=
    fun c hc => det_norm_one σ hσσ hc
  obtain ⟨lam, hlam, hs1, hs2, hne⟩ := exists_lam σ hσ hσσ hK hq a _ (hdet a ha)
  obtain ⟨kap, hkap⟩ := hilbert90 σ hσ hK (by omega) _ (hdet b hb)
  have key := levi_eg_concrete hσσ ha hb lam kap hlam hkap hs1 hs2 hne
  rw [hab] at key
  -- `dI 1 M 1` as an element of `SUI`
  have hMI : dI 1 M 1 ∈ SUI σ k :=
    ⟨dI_mem_UI hσσ 1 M 1 (by simp) hM.1, by rw [coe_dI, det_dB]; simpa using hM.2⟩
  have hMI' : dI 1 M⁻¹ 1 ∈ SUI σ k := by
    have := (SUI σ k).inv_mem hMI
    rwa [dI_inv, inv_one] at this
  have hx' : dI 1 M 1 * x * (dI 1 M 1)⁻¹ ∈ RI σ hσσ k := by
    have := hN_R hσσ hMI' hx
    rw [dI_inv, inv_one, inv_inv] at this
    have e : dI 1 M⁻¹ 1 = (dI 1 M 1)⁻¹ := by rw [dI_inv, inv_one]
    rwa [e] at this
  have hfin : SU3.IsCommIn (SUI σ k) (Φ K k g) := by
    have := key _ hx' z hz
    have e : dI 1 M 1 * x * (dI 1 M 1)⁻¹ * dI 1 M 1 * z = Φ K k g := by
      rw [hgd]; group
    rwa [e] at this
  exact isCommIn_of_Φ k hfin

end CFSG.LeanEval.Ore.SUn
