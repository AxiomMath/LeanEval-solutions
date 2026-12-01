module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.ArithDefs

set_option maxSynthPendingDepth 3

/-!
# Spreading out an abelian variety: the models `R[1/s] ⊆ K'`

`InvertAt R R₁ s` says `R₁ = R[1/s]` as subrings of `K'`.  We show `R[1/s]` exists, is again a model,
and is a localization `Away s` of `R` (with the inclusion as algebra structure).
-/

@[expose] public noncomputable section

universe u

namespace KLOS.MordellWeil.Weak.Spreading

open KLOS.MordellWeil.Weak

variable {K' : Type u} [Field K']

/-- `R₁ = R[1/s]` inside `K'`. -/
def InvertAt (R R₁ : Subalgebra ℤ K') (s : K') : Prop :=
  s ≠ 0 ∧ s ∈ R ∧ s⁻¹ ∈ R₁ ∧ R ≤ R₁ ∧ ∀ x ∈ R₁, ∃ (n : ℕ) (r : K'), r ∈ R ∧ x = r / s ^ n

theorem InvertAt.le {R R₁ : Subalgebra ℤ K'} {s : K'} (h : InvertAt R R₁ s) : R ≤ R₁ := h.2.2.2.1

/-- `R[1/s]` exists as a subalgebra of `K'`. -/
theorem exists_invertAt (R : Subalgebra ℤ K') (s : K') (hs : s ≠ 0) (hsR : s ∈ R) :
    ∃ R₁ : Subalgebra ℤ K', InvertAt R R₁ s := by
  refine ⟨{ carrier := {x | ∃ (n : ℕ) (r : K'), r ∈ R ∧ x = r / s ^ n }
            mul_mem' := ?_, add_mem' := ?_, algebraMap_mem' := ?_ }, hs, hsR, ?_, ?_, ?_⟩
  · rintro _ _ ⟨n, r, hr, rfl⟩ ⟨m, r', hr', rfl⟩
    exact ⟨n + m, r * r', R.mul_mem hr hr', by rw [pow_add]; field_simp⟩
  · rintro _ _ ⟨n, r, hr, rfl⟩ ⟨m, r', hr', rfl⟩
    refine ⟨n + m, r * s ^ m + r' * s ^ n, R.add_mem (R.mul_mem hr (R.pow_mem hsR m))
      (R.mul_mem hr' (R.pow_mem hsR n)), ?_⟩
    rw [pow_add]; field_simp
  · intro z
    exact ⟨0, algebraMap ℤ K' z, R.algebraMap_mem z, by simp⟩
  · exact ⟨1, 1, R.one_mem, by simp⟩
  · intro x hx
    exact ⟨0, x, hx, by simp⟩
  · exact fun x hx => hx

theorem isScalarTower_of_compat {R R₁ : Subalgebra ℤ K'} [Algebra R R₁]
    (hc : ∀ x : R, ((algebraMap R R₁ x : R₁) : K') = (x : K')) : IsScalarTower R R₁ K' :=
  IsScalarTower.of_algebraMap_eq fun x => (hc x).symm

theorem isLocalization_of_invertAt {R R₁ : Subalgebra ℤ K'} [Algebra R R₁] {s : K'}
    (h : InvertAt R R₁ s) (hc : ∀ x : R, ((algebraMap R R₁ x : R₁) : K') = (x : K')) :
    IsLocalization.Away (⟨s, h.2.1⟩ : R) R₁ := by
  obtain ⟨hs0, hsR, hsi, hle, hR₁⟩ := h
  let s' : R := ⟨s, hsR⟩
  refine ⟨?_, ?_, ?_⟩
  · have hu : IsUnit (algebraMap R R₁ s') :=
      IsUnit.of_mul_eq_one (⟨s⁻¹, hsi⟩ : R₁)
        (Subtype.ext (by change (algebraMap R R₁ s' : K') * s⁻¹ = 1
                         rw [hc]; exact mul_inv_cancel₀ hs0))
    rintro ⟨_, n, rfl⟩
    simpa only [map_pow] using hu.pow n
  · intro z
    obtain ⟨n, r, hr, hz⟩ := hR₁ z.1 z.2
    refine ⟨(⟨r, hr⟩, ⟨s' ^ n, n, rfl⟩), Subtype.ext ?_⟩
    change (z : K') * ((algebraMap R R₁ (s' ^ n) : R₁) : K') = ((algebraMap R R₁ ⟨r, hr⟩ : R₁) : K')
    rw [hc, hc]
    change (z : K') * s ^ n = r
    rw [hz]; field_simp
  · intro x y hxy
    exact ⟨1, by
      have : x = y := Subtype.ext (by
        have := congrArg Subtype.val hxy
        rwa [hc, hc] at this)
      rw [this]⟩

/-- `R[1/s]` is again a model. -/
theorem isModel_of_invertAt {R R₁ : Subalgebra ℤ K'} [IsModel R] {s : K'} (h : InvertAt R R₁ s) :
    IsModel R₁ := by
  letI : Algebra R R₁ := (Subalgebra.inclusion h.le).toRingHom.toAlgebra
  have hc : ∀ x : R, ((algebraMap R R₁ x : R₁) : K') = (x : K') := fun x => rfl
  have hloc := isLocalization_of_invertAt h hc
  obtain ⟨hs0, hsR, hsi, hle, hR₁⟩ := h
  haveI : IsScalarTower R R₁ K' := isScalarTower_of_compat hc
  let s' : R := ⟨s, hsR⟩
  haveI : IsLocalization.Away s' R₁ := hloc
  have hS : Submonoid.powers s' ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (fun h => hs0 (congrArg Subtype.val h))
  haveI hfr : IsFractionRing R₁ K' :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers s') R₁ K'
  haveI : IsIntegrallyClosed R₁ := isIntegrallyClosed_of_isLocalization R₁ (Submonoid.powers s') hS
  haveI := IsLocalization.Away.finitePresentation (R := R) (S := R₁) s'
  haveI : Algebra.FiniteType R R₁ := inferInstance
  haveI : Algebra.FiniteType ℤ R₁ := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have h2 : IsUnit (2 : R₁) := by
    have := (IsModel.two (R := R)).map (algebraMap R R₁)
    rwa [map_ofNat] at this
  exact { two := h2 }

end KLOS.MordellWeil.Weak.Spreading

end
