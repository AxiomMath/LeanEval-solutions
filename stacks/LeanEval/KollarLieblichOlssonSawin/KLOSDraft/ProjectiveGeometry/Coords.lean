module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Frame

set_option maxSynthPendingDepth 3

/-!
# The coordinate ring homomorphism, on every coordinate line
-/

@[expose] public noncomputable section

universe u v u' v'

namespace KLOS

open Projectivization

variable {K : Type u} {L : Type u'} {V : Type v} {W : Type v'} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  {f : Projectivization K V ≃ Projectivization L W}

section
variable (hf : ∀ p q r, ProjCollinear p q r ↔ ProjCollinear (f p) (f q) (f r))
include hf

/-- For a normalized frame, there is a ring homomorphism `φ` with `f [a eᵢ + eⱼ] = [φ a e'ᵢ + e'ⱼ]`
for all `i ≠ j`. -/
theorem exists_ringHom_coord {ι : Type*} [DecidableEq ι] {e : ι → V} (h : LinearIndependent K e)
    {e' : ι → W} (h1 : ∀ i, Corr f (e i) (e' i))
    (h2 : ∀ i j, i ≠ j → Corr f (e i + e j) (e' i + e' j))
    {i0 i1 i2 : ι} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    ∃ φ : K →+* L, ∀ i j, i ≠ j → ∀ a : K, Corr f (a • e i + e j) (φ a • e' i + e' j) := by
  classical
  have hex : ∀ a : K, ∃ s : L, Corr f (a • e i0 + e i1) (s • e' i0 + e' i1) := by
    intro a
    have hli : LI2 K (e i0) (e i1) := li2_of_linearIndependent h h01
    have hx : a • e i0 + e i1 ≠ 0 := by
      intro h0
      have := hli a 1 (by simpa using h0)
      simp at this
    obtain ⟨α, β, hc, -, hβ⟩ := Corr.linePar hf (h1 i0) (h1 i1) hli hx
      (a := a) (b := 1) (by module)
    have hβ' := hβ one_ne_zero
    refine ⟨β⁻¹ * α, ?_⟩
    have := hc.smul_right (inv_ne_zero hβ')
    rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ', one_smul] at this
  choose σ hσ using hex
  have F : Frame3 f (e i0) (e i2) (e i1) (e' i0) (e' i2) (e' i1) :=
    Frame3.of_normalized h h1 h2 h02 h01 (Ne.symm h12)
  obtain ⟨φ, hφ⟩ := F.exists_ringHom hf hσ
  have hφσ : ∀ a, Corr f (a • e i0 + e i1) (φ a • e' i0 + e' i1) := by
    intro a; rw [hφ]; exact hσ a
  refine ⟨φ, ?_⟩
  -- C 0 j for all j ≠ i0
  have c0 : ∀ j, j ≠ i0 → ∀ a : K, Corr f (a • e i0 + e j) (φ a • e' i0 + e' j) := by
    intro j hj a
    by_cases hj1 : j = i1
    · subst hj1; exact hφσ a
    · have F' : Frame3 f (e i0) (e j) (e i1) (e' i0) (e' j) (e' i1) :=
        Frame3.of_normalized h h1 h2 (Ne.symm hj) h01 hj1
      have := F'.transfer hf hφσ a
      exact this
  have cj0 : ∀ j, j ≠ i0 → ∀ a : K, Corr f (a • e j + e i0) (φ a • e' j + e' i0) := by
    intro j hj a
    exact (h1 i0).swap_coord φ (c0 j hj) a
  intro i j hij a
  by_cases hi : i = i0
  · subst hi; exact c0 j (Ne.symm hij) a
  by_cases hj : j = i0
  · subst hj; exact cj0 i hi a
  have F' : Frame3 f (e i) (e j) (e i0) (e' i) (e' j) (e' i0) :=
    Frame3.of_normalized h h1 h2 hij hi hj
  exact F'.transfer hf (cj0 i hi) a

end

end KLOS

end
