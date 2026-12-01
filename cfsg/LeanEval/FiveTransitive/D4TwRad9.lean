module

public import LeanEval.FiveTransitive.D4TwRad8

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

section Forms2

variable {K : Type} [Field K] [Fintype K] (σ : K →+* K) (hσ3 : ∀ c, σ (σ (σ c)) = c)

theorem mem_F0 {s : K} (h : σ s = s) : s ∈ F0 σ := RingHom.mem_eqLocusField.2 (by simpa using h)

theorem F0_smul (l : F0 σ) (c : K) : l • c = (l : K) * c := rfl

include hσ3

/-- the `F_q`-bilinear pairing `K × K → F_q` of orbit `A` with orbit `B`. -/
@[expose] noncomputable def bA : K →ₗ[F0 σ] K →ₗ[F0 σ] F0 σ :=
  LinearMap.mk₂ (F0 σ) (fun c d => ⟨Sab σ c d, mem_F0 σ (Sab_fixed σ hσ3 c d)⟩)
    (fun c c' d => by
      apply Subtype.ext
      simp only [Sab_eq, map_add, Subfield.coe_add]
      ring)
    (fun l c d => by
      apply Subtype.ext
      have hl := hF0 σ l
      simp only [Sab_eq, F0_smul, map_mul, hl, Subfield.coe_mul, smul_eq_mul]
      ring)
    (fun c d d' => by
      apply Subtype.ext
      simp only [Sab_eq, map_add, Subfield.coe_add]
      ring)
    (fun l c d => by
      apply Subtype.ext
      have hl := hF0 σ l
      simp only [Sab_eq, F0_smul, map_mul, hl, Subfield.coe_mul, smul_eq_mul]
      ring)

@[expose] noncomputable def bB : K →ₗ[F0 σ] K →ₗ[F0 σ] F0 σ :=
  LinearMap.mk₂ (F0 σ) (fun d c => ⟨Sba σ d c, mem_F0 σ (Sba_fixed σ hσ3 d c)⟩)
    (fun c c' d => by
      apply Subtype.ext
      simp only [Sba_formula, map_add, Subfield.coe_add]
      ring)
    (fun l c d => by
      apply Subtype.ext
      have hl := hF0 σ l
      simp only [Sba_formula, F0_smul, map_mul, hl, Subfield.coe_mul, smul_eq_mul]
      ring)
    (fun c d d' => by
      apply Subtype.ext
      simp only [Sba_formula, map_add, Subfield.coe_add]
      ring)
    (fun l c d => by
      apply Subtype.ext
      have hl := hF0 σ l
      simp only [Sba_formula, F0_smul, map_mul, hl, Subfield.coe_mul, smul_eq_mul]
      ring)

theorem bA_apply (c d : K) : ((bA σ hσ3 c d : F0 σ) : K) = Sab σ c d := rfl

theorem bB_apply (d c : K) : ((bB σ hσ3 d c : F0 σ) : K) = Sba σ d c := rfl

end Forms2

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
