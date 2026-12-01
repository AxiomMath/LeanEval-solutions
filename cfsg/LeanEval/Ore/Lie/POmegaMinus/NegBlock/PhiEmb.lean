module

import TauCeti.Algebra.Group.Units.Basic

public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.PhiDt
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Omega

/-!
# `Dt α · emb(a) ∈ Ω_{m+1}` from a determinant and a square-class condition on `a`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CliffordAlgebra CFSG.ClassicalGroups.Orthogonal
  CFSG.ClassicalInvolution CFSG.LieType.Universal.Spin
open scoped commutatorElement

variable {m : ℕ} {K : Type} [Field K] {b c : K}

theorem iso_mem_og (b c : K) {M : ℕ} {z : GL (Idx M) K} (hz : z ∈ Iso M K b c) :
    toLinEquiv (Idx M) K z ∈ orthogonalGroup (qs M K b c) := by
  rw [iso_eq_comap] at hz; exact hz

theorem emb0_iso (b c : K) {a : GL (Idx m) K} (ha : a ∈ Iso m K b c) :
    embGL0 m K a ∈ Iso (m + 1) K b c :=
  iso_of_isoG' b c (emb0_mem_isoG b c (isoG_of_iso' b c ha))

/-- `Φ` is compatible with the block embedding `embGL0`. -/
theorem phi_embGL0 [Finite K] [Invertible (2 : K)] (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (a : GL (Idx m) K) (ha : a ∈ Iso m K b c) :
    detSpinorNorm (nondegenerate_quadMinus_of_finite (m + 2) K hbc)
        ⟨toLinEquiv (Idx (m + 1)) K (embGL0 m K a), iso_mem_og b c (emb0_iso b c ha)⟩ =
      detSpinorNorm (nondegenerate_quadMinus_of_finite (m + 1) K hbc)
        ⟨toLinEquiv (Idx m) K a, iso_mem_og b c ha⟩ := by
  have hs : (qs m K b c).Nondegenerate := nondegenerate_quadMinus_of_finite (m + 1) K hbc
  have hb : (qs (m + 1) K b c).Nondegenerate := nondegenerate_quadMinus_of_finite (m + 2) K hbc
  have D := firstData m K b c
  have h := (firstData m K b c).detSpinorNorm_embO hs hb ⟨toLinEquiv (Idx m) K a, iso_mem_og b c ha⟩
  rw [← h]
  congr 1
  apply Subtype.ext
  exact ((firstData m K b c).embO_toLin a ha).symm

/-- `Dt α · emb a ∈ Ω_{m+1}` when `det a = 1` and the square class of `α` cancels that of `a`. -/
theorem mem_omega_Dt_emb [Finite K] [Invertible (2 : K)] (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hm : 1 ≤ m) (a : GL (Idx m) K) (ha : a ∈ Iso m K b c) (α : Kˣ)
    (hdet : (detSpinorNorm (nondegenerate_quadMinus_of_finite (m + 1) K hbc)
        ⟨toLinEquiv (Idx m) K a, iso_mem_og b c ha⟩).1 = 1)
    (hcl : squareClassHom α * (detSpinorNorm (nondegenerate_quadMinus_of_finite (m + 1) K hbc)
        ⟨toLinEquiv (Idx m) K a, iso_mem_og b c ha⟩).2 = 1) :
    Dt m K α * embGL0 m K a ∈ OmegaM (m + 1) K b c := by
  have hz : Dt m K α * embGL0 m K a ∈ Iso (m + 1) K b c :=
    Subgroup.mul_mem _ (Dt_mem_iso b c α) (emb0_iso b c ha)
  refine mem_omega_of_phi (M := m + 1) (by omega) hbc _ hz ?_
  have hmul : (⟨toLinEquiv (Idx (m + 1)) K (Dt m K α * embGL0 m K a), iso_mem_og b c hz⟩ :
      orthogonalGroup (qs (m + 1) K b c)) =
      ⟨toLinEquiv (Idx (m + 1)) K (Dt m K α), Dt_mem_og b c α⟩ *
        ⟨toLinEquiv (Idx (m + 1)) K (embGL0 m K a), iso_mem_og b c (emb0_iso b c ha)⟩ :=
    Subtype.ext (map_mul _ _ _)
  rw [hmul, map_mul, phi_Dt hbc α, phi_embGL0 hbc a ha]
  refine Prod.ext ?_ ?_
  · simpa using hdet
  · simpa using hcl

end CFSG.LeanEval.Ore.OmegaMinus
