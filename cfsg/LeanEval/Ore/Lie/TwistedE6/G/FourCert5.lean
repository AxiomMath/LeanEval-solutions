module

public import LeanEval.Ore.Lie.TwistedE6.G.FourCert4
public import LeanEval.Ore.Lie.TwistedE6.G.FourCertD_p_c6_f
public import LeanEval.Ore.Lie.TwistedE6.G.FourCertD_p_c6_fi
public import LeanEval.Ore.Lie.TwistedE6.G.FourCertD_p_c7_f
public import LeanEval.Ore.Lie.TwistedE6.G.FourCertD_p_c7_fi
public import LeanEval.Ore.Lie.TwistedE6.G.FourCertD_m_c6_f
public import LeanEval.Ore.Lie.TwistedE6.G.FourCertD_m_c6_fi
public import LeanEval.Ore.Lie.TwistedE6.G.FourCertD_m_c7_f
public import LeanEval.Ore.Lie.TwistedE6.G.FourCertD_m_c7_fi

/-!
# ²E₆(4), node 0: `su6_cert` — no cube root of unity `c ≠ 1` is an eigenvalue of `Ad(φ₆ f)` on `LspanC`

For the concrete source `f` with `G = diag(B, J (B^*)⁻¹ J)` over `GF16`: if `c • (F X F⁻¹) = X`
for `X` in `LspanC K s` (`s = ±1`), `c³ = 1`, `c ≠ 1`, then `X = 0`; likewise for `f⁻¹`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcResidue
  CFSG.LieType.Steinberg.TwistedE6 Matrix
open scoped MatrixGroups

theorem ks_p_spec : KsSpec 1 ks_p_c6_f := by unfold KsSpec ks_p_c6_f; decide +kernel
theorem ks_m_spec : KsSpec (-1) ks_m_c6_f := by unfold KsSpec ks_m_c6_f; decide +kernel

theorem gf16_cube_roots : ∀ x : GF16, x ^ 3 = 1 → x ≠ 1 → x = GF16.ofN 6 ∨ x = GF16.ofN 7 := by
  decide +kernel

variable {K : Type*} [Field K]

/-- the generic assembly from certificates -/
theorem su6_cert_gen (e : GF16 →+* K) (he : Function.Bijective e) (g : SL(6, K))
    (G Gi : Matrix (Fin 6) (Fin 6) GF16)
    (F0 : Matrix (Fin e6Data.d) (Fin e6Data.d) GF16)
    (hg : (g : Matrix (Fin 6) (Fin 6) K) = G.map e)
    (hgi : ((g⁻¹ : SL(6, K)) : Matrix (Fin 6) (Fin 6) K) = Gi.map e) (hF0 : F0 = N6' G Gi)
    (hcert : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ c0 : GF16, (c0 = GF16.ofN 6 ∨ c0 = GF16.ofN 7) →
      ∃ (ks : List ℕ) (pos : List (ℕ × ℕ)) (Q L : List (List ℕ)), KsSpec s ks ∧ CertOK F0 c0 ks pos Q L)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (c : K) (hc3 : c ^ 3 = 1) (hc1 : c ≠ 1)
    (X : Module.End K (Fin e6Data.d →₀ K)) (hX : X ∈ LspanC K s)
    (h : c • (e6Data_valid.endo K (su6phi K g) * X * e6Data_valid.endo K (su6phi K g)⁻¹) = X) :
    X = 0 := by
  have hFm : e6Data_valid.endo K (su6phi K g) = toEndM (F0.map e) := by
    rw [endo_su6phi]
    have h1 : phi6 K g = toEndM (N6 K g) := rfl
    rw [h1, N6_eq, hg, hgi, hF0, N6'_map]
  obtain ⟨c0, rfl⟩ : ∃ c0 : GF16, c = e c0 := by
    obtain ⟨a, ha⟩ := he.2 c
    exact ⟨a, ha.symm⟩
  have hc0_3 : c0 ^ 3 = 1 := by
    apply he.1
    simpa using hc3
  have hc0_1 : c0 ≠ 1 := fun h1 => hc1 (by rw [h1, map_one])
  have hc06 := gf16_cube_roots c0 hc0_3 hc0_1
  obtain ⟨ks, pos, Q, L, hks, hc⟩ := hcert s hs c0 hc06
  have hinv : e6Data_valid.endo K (su6phi K g)⁻¹ * e6Data_valid.endo K (su6phi K g) = 1 :=
    e6Data_valid.endo_inv_mul K _
  have h' : (e c0) • (toEndM (F0.map e) * X) = X * toEndM (F0.map e) := by
    rw [← hFm]
    calc (e c0) • (e6Data_valid.endo K (su6phi K g) * X) =
          ((e c0) • (e6Data_valid.endo K (su6phi K g) * X * e6Data_valid.endo K (su6phi K g)⁻¹)) *
            e6Data_valid.endo K (su6phi K g) := by
          rw [smul_mul_assoc, mul_assoc (e6Data_valid.endo K (su6phi K g) * X), hinv, mul_one]
      _ = X * e6Data_valid.endo K (su6phi K g) := by rw [h]
  exact cert_span e hks hc X hX h'

end CFSG.LeanEval.Ore.TwistedE6Core
