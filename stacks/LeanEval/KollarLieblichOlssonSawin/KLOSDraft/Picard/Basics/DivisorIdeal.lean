module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.LocAlg
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassSurjective

set_option maxSynthPendingDepth 3

/-!
# The ideal sheaf `𝒪_X(-D)` of an effective Weil divisor, as a "divisorial" ideal sheaf

For a Weil divisor `D` on an integral locally Noetherian scheme, `divisorIdeal D` is the ideal
sheaf whose sections over an affine open `U` are those `a ∈ Γ(X, U)` with `ord_Z a ≥ D_Z` for
every prime divisor `Z` meeting `U` (this is the ideal of `𝒪_X(-D)` when `D ≥ 0`; unlike
`positiveWeilIdeal` it uses symbolic rather than ordinary powers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- Sections of `U` vanishing to order `≥ n` along `Z` (everything if `Z` does not meet `U`). -/
def orderIdeal (n : ℕ) (Z : PrimeDivisor X) (U : X.Opens) : Ideal Γ(X, U) :=
  if h : Z.genericPoint ∈ U then
    (IsLocalRing.maximalIdeal (X.presheaf.stalk Z.genericPoint) ^ n).comap
      (X.presheaf.germ U Z.genericPoint h).hom
  else ⊤

theorem orderIdeal_of_mem (n : ℕ) (Z : PrimeDivisor X) {U : X.Opens} (h : Z.genericPoint ∈ U) :
    orderIdeal n Z U = (IsLocalRing.maximalIdeal (X.presheaf.stalk Z.genericPoint) ^ n).comap
      (X.presheaf.germ U Z.genericPoint h).hom := dif_pos h

theorem orderIdeal_of_not_mem (n : ℕ) (Z : PrimeDivisor X) {U : X.Opens}
    (h : Z.genericPoint ∉ U) : orderIdeal n Z U = ⊤ := dif_neg h

theorem orderIdeal_zero (Z : PrimeDivisor X) (U : X.Opens) : orderIdeal 0 Z U = ⊤ := by
  unfold orderIdeal
  split_ifs <;> simp

/-- The ideal sheaf of sections vanishing to order `≥ D_Z` along each prime divisor `Z`. -/
def divisorIdeal (D : WeilDivisor X) : X.IdealSheafData where
  ideal U := ⨅ Z : PrimeDivisor X, orderIdeal (D.val Z).toNat Z U.1
  map_ideal_basicOpen U f := by
    haveI := U.2.isLocalization_basicOpen f
    show Ideal.map _ _ = ⨅ Z : PrimeDivisor X, orderIdeal (D.val Z).toNat Z (X.basicOpen f)
    refine map_iInf_away f (fun Z => orderIdeal (D.val Z).toNat Z U.1)
      (fun Z => orderIdeal (D.val Z).toNat Z (X.basicOpen f)) ?_ ?_
    · refine (finite_primeDivisors_meeting_affine D U).subset fun Z hZ => ?_
      simp only [Set.mem_setOf_eq, ne_eq] at hZ ⊢
      by_cases hη : Z.genericPoint ∈ U.1
      · refine ⟨?_, Z.genericPoint, ?_, hη⟩
        · intro h0
          rw [h0] at hZ
          exact hZ (orderIdeal_zero Z U.1)
        · rw [PrimeDivisor.support_eq_closure_genericPoint]
          exact subset_closure rfl
      · exact absurd (orderIdeal_of_not_mem _ Z hη) hZ
    · intro Z
      by_cases hU : Z.genericPoint ∈ U.1
      · by_cases hf : Z.genericPoint ∈ X.basicOpen f
        · left
          rw [orderIdeal_of_mem _ Z hU, orderIdeal_of_mem _ Z (U := X.basicOpen f) hf,
            Ideal.comap_comap]
          congr 1
          ext a
          exact (X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le f)) _ hf a).symm
        · right
          refine ⟨orderIdeal_of_not_mem _ Z hf, (D.val Z).toNat, ?_⟩
          rw [orderIdeal_of_mem _ Z hU, Ideal.mem_comap, map_pow]
          refine Ideal.pow_mem_pow ?_ _
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          exact fun h => hf ((X.mem_basicOpen f _ hU).mpr h)
      · left
        have : Z.genericPoint ∉ X.basicOpen f := fun h => hU (X.basicOpen_le f h)
        rw [orderIdeal_of_not_mem _ Z hU, orderIdeal_of_not_mem _ Z this]
        simp

end KLOS

end
