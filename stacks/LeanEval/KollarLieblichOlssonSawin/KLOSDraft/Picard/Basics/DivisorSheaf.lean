module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.DivisorCartier
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.NormalWeilDivisorInvertible
public import StacksFrontier.AlgebraicGeometry.Divisors.CanonicalSectionNonvanishing

set_option maxSynthPendingDepth 3

/-!
# `𝒪_X(D)` for an effective Weil divisor `D` that is Cartier
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem divisorIdeal_isEffectiveCartier (D : WeilDivisor X) (hD : ∀ Z, 0 ≤ D.val Z)
    (hC : ∀ x, IsCartierAtD D x) :
    Stacks.Divisors.IsEffectiveCartierDivisor (divisorIdeal D) :=
  isEffectiveCartierDivisor_of_stalk_regular_principal _ fun x _ => by
    obtain ⟨g, hg0, hg⟩ := stalkOrderIdeal_eq_span D hD (hC x)
    exact ⟨g, isRegular_iff_ne_zero.mpr hg0, by rw [stalk_divisorIdeal, hg]⟩

theorem stalkOrderIdeal_genericPoint (D : WeilDivisor X) (Z : PrimeDivisor X) :
    stalkOrderIdeal D Z.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk Z.genericPoint) ^ (D.val Z).toNat := by
  apply le_antisymm
  · intro b hb
    rw [stalkOrderIdeal, Submodule.mem_iInf] at hb
    have := (Submodule.mem_iInf _).mp (hb Z) specializes_rfl
    rw [Ideal.mem_comap] at this
    simpa using this
  · intro b hb
    rw [stalkOrderIdeal, Submodule.mem_iInf]
    intro W
    rw [Submodule.mem_iInf]
    intro hW
    have : Z = W := PrimeDivisor.eq_of_genericPoint_mem_support
      (Z := Z) (W := W) (by rw [mem_support_iff_specializes]; exact hW)
    subst this
    rw [Ideal.mem_comap]
    simpa using hb

theorem divisorIdeal_class (D : WeilDivisor X) (hD : ∀ Z, 0 ≤ D.val Z)
    (hC : ∀ x, IsCartierAtD D x) :
    letI := divisorIdeal_isEffectiveCartier D hD hC
    weilDivisorClassOfInvertibleSheaf X
        (Stacks.Divisors.modulesInvertibleSheaf (divisorIdeal D)) =
      (D : weilDivisorClassGroup X) := by
  haveI := divisorIdeal_isEffectiveCartier D hD hC
  refine weilDivisorClassOfInvertibleSheaf_eq_of_forall_ord (divisorIdeal D) D fun Z c hc => ?_
  rw [stalk_divisorIdeal, stalkOrderIdeal_genericPoint] at hc
  haveI := isDiscreteValuationRing_stalk_of_coheight_eq_one Z.coheight_genericPoint
  have := ord_algebraMap_eq_of_span_eq_maximalIdeal_pow Z.genericPoint Z.coheight_genericPoint c
    _ hc.symm
  rw [this]
  exact (Int.toNat_of_nonneg (hD Z)).symm

theorem stalkOrderIdeal_eq_top_iff (D : WeilDivisor X) (hD : ∀ Z, 0 ≤ D.val Z) (x : X) :
    stalkOrderIdeal D x = ⊤ ↔ ∀ Z : PrimeDivisor X, Z.genericPoint ⤳ x → D.val Z = 0 := by
  constructor
  · intro h Z hZ
    by_contra hne
    have hpos : 0 < (D.val Z).toNat := by have := hD Z; omega
    have h1 : (1 : X.presheaf.stalk x) ∈ stalkOrderIdeal D x := by rw [h]; trivial
    rw [stalkOrderIdeal, Submodule.mem_iInf] at h1
    have h2 := (Submodule.mem_iInf _).mp (h1 Z) hZ
    rw [Ideal.mem_comap, map_one] at h2
    have h3 : (1 : X.presheaf.stalk Z.genericPoint) ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk Z.genericPoint) :=
      Ideal.pow_le_self hpos.ne' h2
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  · intro h
    rw [eq_top_iff]
    intro b _
    rw [stalkOrderIdeal, Submodule.mem_iInf]
    intro Z
    rw [Submodule.mem_iInf]
    intro hZ
    rw [Ideal.mem_comap, h Z hZ]
    simp

theorem mem_supportSet_divisorIdeal_iff (D : WeilDivisor X) (hD : ∀ Z, 0 ≤ D.val Z) (x : X) :
    x ∈ (divisorIdeal D).supportSet ↔ ∃ Z : PrimeDivisor X, Z.genericPoint ⤳ x ∧ D.val Z ≠ 0 := by
  rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
  have h1 := IdealSheafData.stalk_eq_top_iff_notMem_support (divisorIdeal D) x
  rw [stalk_divisorIdeal, stalkOrderIdeal_eq_top_iff D hD x] at h1
  constructor
  · intro hx
    by_contra hne
    push Not at hne
    exact (h1.mp hne) hx
  · rintro ⟨Z, hZ, hne⟩
    by_contra hx
    exact hne (h1.mpr hx Z hZ)

end KLOS

end
