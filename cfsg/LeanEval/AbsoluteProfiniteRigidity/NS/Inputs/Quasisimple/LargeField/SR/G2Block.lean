module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.G2Basic

/-!
# Node `lf-SR-G2-block`: `U ≤ ²G₂(q)` is `StdCover`ed by 12 field automorphisms

Central series `U > {t = 0} > {t = b = 0} > 1`; each layer is a scalar layer
(`sr_scalar_layer`, `M = 4`, `c = 2`); the torus acts by `s^{2θ-1}, s^{1-θ}, s^θ` and every
required scalar is reached (bijections, resp. `gcd(θ-1, q-1) = 2` with exponent `2`).
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.Walter.Ree.Model NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField.AutForm

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime]
  (hK : Nat.card K = 3 ^ (2 * a + 1))

theorem g2_smallReeSigma_zero : smallReeSigma a (0 : K) = 0 := smallReeSigma_zero

theorem sU_twComm (σ : K ≃+* K) (s : Kˣ) (t b c : K) :
    twComm (MulAut.conj (sH (a := a) hK s) * ReeTag.G2.reeGammaFieldAut K a σ) (sU hK t b c) =
      (sU hK t b c)⁻¹ * sU hK (chi0 a s * σ t) (chi2 a s * σ b) (chi3 a s * σ c) := by
  rw [twComm, sU_act]

theorem prod_sU_fst : ∀ {n : ℕ} (u b c : Fin n → K), ∃ B C : K,
    prodFin (fun i => sU (a := a) hK (u i) (b i) (c i)) = sU hK (∑ i, u i) B C
  | 0, u, b, c => ⟨0, 0, by simp [prodFin, sU_zero]⟩
  | n + 1, u, b, c => by
    obtain ⟨B, C, h⟩ := prod_sU_fst (fun i : Fin n => u i.succ)
      (fun i : Fin n => b i.succ) (fun i : Fin n => c i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ] at h ⊢
    rw [h, sU_mul]
    exact ⟨_, _, rfl⟩

theorem prod_sU_mid : ∀ {n : ℕ} (b c : Fin n → K),
    prodFin (fun i => sU (a := a) hK 0 (b i) (c i)) = sU hK 0 (∑ i, b i) (∑ i, c i)
  | 0, b, c => by simp [prodFin, sU_zero]
  | n + 1, b, c => by
    have h := prod_sU_mid (fun i : Fin n => b i.succ) (fun i : Fin n => c i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ] at h ⊢
    rw [h, sU_mul]
    simp [smallReeSigma_zero]

/-- coordinate extraction -/
@[expose] def cd (g : ReeTag.G2.reeGamma K a) : K × K × K :=
  Function.invFun (fun p : K × K × K => sU (a := a) hK p.1 p.2.1 p.2.2) g

theorem cd_sU (t b c : K) : cd (a := a) hK (sU hK t b c) = (t, b, c) := by
  have hinj : Function.Injective (fun p : K × K × K => sU (a := a) hK p.1 p.2.1 p.2.2) := by
    rintro ⟨t, b, c⟩ ⟨t', b', c'⟩ h
    obtain ⟨h1, h2, h3⟩ := sU_inj hK h
    simp only at h1 h2 h3
    rw [h1, h2, h3]
  exact Function.leftInverse_invFun hinj (t, b, c)

/-- Sets of the central series. -/
@[expose] def N0 : Set (ReeTag.G2.reeGamma K a) := {g | ∃ t b c, g = sU hK t b c}
@[expose] def N1 : Set (ReeTag.G2.reeGamma K a) := {g | ∃ b c, g = sU hK 0 b c}
@[expose] def N2 : Set (ReeTag.G2.reeGamma K a) := {g | ∃ c, g = sU hK 0 0 c}

include hK in
theorem unit_exists_chi0 (lam : K) (h0 : lam ≠ 0) : ∃ s : Kˣ, chi0 a s = lam ^ 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbij, -⟩ := small_Ree_field_power_identities a K hK
  obtain ⟨s, hs⟩ := hbij.2 (Units.mk0 lam h0)
  exact ⟨s, by simpa [chi0] using congrArg (fun x : Kˣ => (x : K)) hs⟩

include hK in
theorem unit_exists_chi3 (lam : K) (h0 : lam ≠ 0) : ∃ s : Kˣ, chi3 a s = lam ^ 1 := by
  have hg : Nat.gcd (3 ^ a) (Nat.card Kˣ) = 1 := by
    rw [Nat.card_units, hK]
    have : Nat.Coprime 3 (3 ^ (2 * a + 1) - 1) := by
      have h1 : 1 ≤ 3 ^ (2 * a + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 3 ∣ 3 ^ (2 * a + 1) := dvd_pow_self 3 (by omega)
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun h => ?_
      omega
    exact Nat.Coprime.pow_left a this
  obtain ⟨s, hs⟩ := sr_exists_pow_gcd (H := Kˣ) (3 ^ a) 1 hg (Units.mk0 lam h0)
  exact ⟨s, by simpa [chi3] using congrArg (fun x : Kˣ => (x : K)) hs⟩

include hK in
theorem unit_exists_chi2 (lam : K) (h0 : lam ≠ 0) : ∃ s : Kˣ, chi2 a s = lam ^ 2 := by
  have hg : Nat.gcd (3 ^ a - 1) (Nat.card Kˣ) = 2 := by
    rw [Nat.card_units, hK]
    exact gcd_three_pow_sub_one a
  obtain ⟨s₀, hs₀⟩ := sr_exists_pow_gcd (H := Kˣ) (3 ^ a - 1) 2 hg (Units.mk0 lam h0)
  refine ⟨s₀⁻¹, ?_⟩
  have hθ : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have e : (s₀⁻¹) ^ (1 - (3 ^ a : ℤ)) = s₀ ^ (3 ^ a - 1) := by
    rw [← zpow_neg_one, ← zpow_mul, ← zpow_natCast]
    congr 1
    push_cast [Nat.cast_sub hθ]
    ring
  rw [chi2, e, hs₀]
  simp


theorem sU_twComm_fst (σ : K ≃+* K) (s : Kˣ) (t : K) :
    ∃ B C : K, twComm (MulAut.conj (sH (a := a) hK s) * ReeTag.G2.reeGammaFieldAut K a σ)
      (sU hK t 0 0) = sU hK (-t + chi0 a s * σ t) B C := by
  rw [sU_twComm, sU_inv, sU_mul]
  exact ⟨_, _, rfl⟩

theorem sU_twComm_mid (σ : K ≃+* K) (s : Kˣ) (b : K) :
    twComm (MulAut.conj (sH (a := a) hK s) * ReeTag.G2.reeGammaFieldAut K a σ)
      (sU hK 0 b 0) = sU hK 0 (chi2 a s * σ b - b) 0 := by
  rw [sU_twComm, sU_inv, sU_mul]
  simp only [map_zero, mul_zero, neg_zero, zero_add, smallReeSigma_zero]
  congr 1 <;> ring

theorem sU_twComm_bot (σ : K ≃+* K) (s : Kˣ) (c : K) :
    twComm (MulAut.conj (sH (a := a) hK s) * ReeTag.G2.reeGammaFieldAut K a σ)
      (sU hK 0 0 c) = sU hK 0 0 (chi3 a s * σ c - c) := by
  rw [sU_twComm, sU_inv, sU_mul]
  simp only [map_zero, mul_zero, neg_zero, zero_add, smallReeSigma_zero]
  congr 1 <;> ring

/-- Generic scalar layer for `G2`. -/
theorem g2_layer (h6 : 2 * (2 + 1) < Nat.card K) (e : ℕ) (he : 0 < e ∧ e ≤ 2)
    (ch : Kˣ → K) (hch : ∀ lam : K, lam ≠ 0 → ∃ s : Kˣ, ch s = lam ^ e)
    (γ : Fin 4 → MulAut (ReeTag.G2.reeGamma K a))
    (hγ : ∀ l, γ l ∈ Set.range (ReeTag.G2.reeGammaFieldAut K a)) :
    ∃ (σ : Fin 4 → (K ≃+* K)) (s : Fin 4 → Kˣ), (∀ l, γ l = ReeTag.G2.reeGammaFieldAut K a (σ l)) ∧
      ∀ y : K, ∃ t : Fin 4 → K, y = ∑ i, (ch (s i) * σ i (t i) - t i) := by
  choose σ hσ using hγ
  obtain ⟨s, hs⟩ := sr_scalar_layer (M := 4) (c := 2) (by norm_num) h6 σ (fun _ => e)
    (fun _ => he) (fun _ s => ch s) (fun _ lam h0 => hch lam h0)
  exact ⟨σ, s, fun l => (hσ l).symm, hs⟩

end NikolovSegal.Quasisimple.LargeField.SR
