module

public import LeanEval.Ore.Lie.TwistedE6.G.FourCert6

/-!
# ²E₆(4), node 0: `su6_cert_fSrc` — the eigenvalue certificates `hcN`, `hcP` for the concrete source
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcResidue
  CFSG.LieType.Steinberg.TwistedE6 Matrix
open scoped MatrixGroups

theorem hcert_f : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ c0 : GF16, (c0 = GF16.ofN 6 ∨ c0 = GF16.ofN 7) →
    ∃ (ks : List ℕ) (pos : List (ℕ × ℕ)) (Q L : List (List ℕ)), KsSpec s ks ∧
      CertOK (matL e6Data.d e6Data.d F0rows) c0 ks pos Q L := by
  intro s hs c0 hc
  have k1 : KsSpec 1 ks_p_c6_f := ks_p_spec
  have k2 : KsSpec (-1) ks_m_c6_f := ks_m_spec
  rcases hs with rfl | rfl <;> rcases hc with rfl | rfl
  · exact ⟨_, _, _, _, k1, cert_p_c6_f⟩
  · exact ⟨_, _, _, _, by unfold KsSpec ks_p_c7_f; decide +kernel, cert_p_c7_f⟩
  · exact ⟨_, _, _, _, k2, cert_m_c6_f⟩
  · exact ⟨_, _, _, _, by unfold KsSpec ks_m_c7_f; decide +kernel, cert_m_c7_f⟩

theorem hcert_fi : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ c0 : GF16, (c0 = GF16.ofN 6 ∨ c0 = GF16.ofN 7) →
    ∃ (ks : List ℕ) (pos : List (ℕ × ℕ)) (Q L : List (List ℕ)), KsSpec s ks ∧
      CertOK (matL e6Data.d e6Data.d F0irows) c0 ks pos Q L := by
  intro s hs c0 hc
  rcases hs with rfl | rfl <;> rcases hc with rfl | rfl
  · exact ⟨_, _, _, _, by unfold KsSpec ks_p_c6_fi; decide +kernel, cert_p_c6_fi⟩
  · exact ⟨_, _, _, _, by unfold KsSpec ks_p_c7_fi; decide +kernel, cert_p_c7_fi⟩
  · exact ⟨_, _, _, _, by unfold KsSpec ks_m_c6_fi; decide +kernel, cert_m_c6_fi⟩
  · exact ⟨_, _, _, _, by unfold KsSpec ks_m_c7_fi; decide +kernel, cert_m_c7_fi⟩

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- **`su6_cert_fSrc`**: no cube root of unity `c ≠ 1` is an eigenvalue of `Ad(φ₆ f)` (resp. `f⁻¹`)
on the level spans `Lsp k (-1)` (resp. `Lsp k 1`), for the concrete source `f = fSrc`. -/
theorem su6_cert_fSrc (hk : Nat.card k = 16) (hFr : ∀ c, θ c = c ^ 4) :
    (∀ c : k, c ^ 3 = 1 → c ≠ 1 → ∀ X ∈ Lsp k (-1),
      c • (Ef (su6Hom θ (fSrc hk hFr)) * X * Ef (su6Hom θ (fSrc hk hFr))⁻¹) = X → X = 0) ∧
    (∀ c : k, c ^ 3 = 1 → c ≠ 1 → ∀ X ∈ Lsp k 1,
      c • (Ef (su6Hom θ (fSrc hk hFr))⁻¹ * X * Ef ((su6Hom θ (fSrc hk hFr))⁻¹)⁻¹) = X → X = 0) := by
  obtain ⟨g, hgdef⟩ : ∃ g : SL(6, k), g = ((fSrc hk hFr : SU6 θ) : SL(6, k)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : GF16 →+* k, e = (e16 hk).toRingHom := ⟨_, rfl⟩
  have hbij : Function.Bijective e := by rw [he]; exact (e16 hk).bijective
  have hg : (g : Matrix (Fin 6) (Fin 6) k) = (matL 6 6 G0rows).map e := by
    rw [hgdef, fSrc_val hk hFr, ← Gsrc_eq, he]; rfl
  have hA : (matL 6 6 G0rows).map e * (matL 6 6 G0irows).map e = 1 := by
    rw [← Matrix.map_mul, G0_mul, Matrix.map_one _ (map_zero e) (map_one e)]
  have hAi : (matL 6 6 G0irows).map e * (matL 6 6 G0rows).map e = 1 := by
    rw [← Matrix.map_mul, G0i_mul, Matrix.map_one _ (map_zero e) (map_one e)]
  have hinvv : ((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) = (matL 6 6 G0irows).map e := by
    have h1 : (g : Matrix (Fin 6) (Fin 6) k) * ((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    calc ((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k)
        = ((matL 6 6 G0irows).map e * (matL 6 6 G0rows).map e) * ((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) := by
          rw [hAi, one_mul]
      _ = (matL 6 6 G0irows).map e * ((g : Matrix (Fin 6) (Fin 6) k) * ((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k)) := by
          rw [hg, Matrix.mul_assoc]
      _ = (matL 6 6 G0irows).map e := by rw [h1, Matrix.mul_one]
  have hginv_inv : ((g⁻¹)⁻¹ : SL(6, k)) = g := inv_inv g
  have hEf : Ef (su6Hom θ (fSrc hk hFr)) = e6Data_valid.endo k (su6phi k g) := by rw [hgdef]; rfl
  have hEfi : Ef (su6Hom θ (fSrc hk hFr))⁻¹ = e6Data_valid.endo k (su6phi k g⁻¹) := by
    rw [map_inv]
    show e6Data_valid.endo k ((su6Hom θ (fSrc hk hFr))⁻¹ : fixedGroup k θ) = _
    rw [Subgroup.coe_inv, hgdef]; rfl
  constructor
  · intro c hc3 hc1 X hX h
    rw [hEf, hEfi] at h
    have h' : c • (e6Data_valid.endo k (su6phi k g) * X * e6Data_valid.endo k (su6phi k g)⁻¹) = X := by
      rw [map_inv] at h
      exact h
    exact su6_cert_gen e hbij g _ _ (matL e6Data.d e6Data.d F0rows) hg hinvv F0_eq hcert_f (-1)
      (Or.inr rfl) c hc3 hc1 X hX h'
  · intro c hc3 hc1 X hX h
    have e1 : Ef ((su6Hom θ (fSrc hk hFr))⁻¹)⁻¹ = e6Data_valid.endo k (su6phi k g) := by
      rw [inv_inv, hEf]
    rw [e1, hEfi] at h
    have hg' : ((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) = (matL 6 6 G0irows).map e := hinvv
    have hgi' : (((g⁻¹)⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) = (matL 6 6 G0rows).map e := by
      rw [hginv_inv]; exact hg
    have h' : c • (e6Data_valid.endo k (su6phi k g⁻¹) * X * e6Data_valid.endo k (su6phi k g⁻¹)⁻¹) = X := by
      rw [map_inv, inv_inv]
      exact h
    exact su6_cert_gen e hbij g⁻¹ _ _ (matL e6Data.d e6Data.d F0irows) hg' hgi' F0i_eq hcert_fi 1
      (Or.inl rfl) c hc3 hc1 X hX h'

end CFSG.LeanEval.Ore.TwistedE6Core
