module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.Generator
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Unramified.Field

set_option maxSynthPendingDepth 3

/-!
# `Frac B / Frac A` is finite separable for `B` finite étale over a domain `A` (helper for node HG)
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Neron.Spec.Proofs

variable {A K B L : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
  [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]

include A B in
theorem finiteDimensional_fractionRing : FiniteDimensional K L := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := A) (M := B))
  have hspan : Submodule.span K (algebraMap B L '' (s : Set B)) = ⊤ := by
    rw [eq_top_iff]
    intro α _
    obtain ⟨a, ha, b, hb⟩ := exists_mul_mem_range (A := A) (B := B) α
    have ha' : algebraMap A K a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha
    have hbmem' : ∀ x : B, algebraMap B L x ∈ Submodule.span K (algebraMap B L '' (s : Set B)) := by
      intro x
      have htop : x ∈ (⊤ : Submodule A B) := trivial
      rw [← hs] at htop
      induction htop using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B L,
          IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hx
    have hbmem := hbmem' b
    have : α = (algebraMap A K a)⁻¹ • algebraMap B L b := by
      rw [hb, IsScalarTower.algebraMap_apply A K L, Algebra.smul_def, map_inv₀, ← mul_assoc]
      have : algebraMap K L (algebraMap A K a) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha'
      field_simp
    rw [this]
    exact Submodule.smul_mem _ _ hbmem
  exact ⟨⟨s.image (algebraMap B L), by simpa using hspan⟩⟩

include A in
theorem isLocalization_map_nonZeroDivisors :
    IsLocalization (Submonoid.map (algebraMap A B) (nonZeroDivisors A)) L := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩
    have : algebraMap A B a ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr (nonZeroDivisors.ne_zero ha)
    exact (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr this |>.isUnit
  · intro z
    obtain ⟨a, ha, b, hb⟩ := exists_mul_mem_range (A := A) (B := B) z
    refine ⟨(b, ⟨algebraMap A B a, a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩), ?_⟩
    simp [hb, IsScalarTower.algebraMap_apply A B L, mul_comm]
  · intro x y h
    exact ⟨1, by simp [IsFractionRing.injective B L h]⟩

theorem isSeparable_fractionRing [Algebra.Etale A B] : Algebra.IsSeparable K L := by
  haveI := isLocalization_map_nonZeroDivisors (A := A) (B := B) (L := L)
  haveI : Algebra.FormallyEtale K L :=
    Algebra.FormallyEtale.localization_map (R := A) (S := B) (Rₘ := K) (Sₘ := L)
      (nonZeroDivisors A)
  haveI : FiniteDimensional K L := finiteDimensional_fractionRing (A := A) (B := B)
  exact Algebra.FormallyUnramified.isSeparable K L

end KLOS.Neron.Spec.Proofs

end
