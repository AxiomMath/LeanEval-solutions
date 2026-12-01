module

public import CFSG.Sporadic.Recognition.LyonsAS44Setup
public import CFSG.Sporadic.Recognition.LyonsAS4NormQuot
public import CFSG.Sporadic.Recognition.LyonsLocalPerfect

/-!
# Ly: the standard 3-element `x₁` is real (inverted by an element of `N(⟨x₁⟩)`)
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open Equiv Equiv.Perm Subgroup CFSG.Sporadic.Recognition.LyonsSims
  CFSG.ComponentClassification.OuterAutomorphisms

theorem exists_inverter {G : Type} [Group G] [Finite G] {t : G}
    {ρ : ↥(centralizer ({t} : Set G)) →* Perm (Fin 11)}
    {x₁ x₂ x₃ : ↥(centralizer ({t} : Set G))} (D : LyData G t ρ) (S : LyStd ρ x₁ x₂ x₃) :
    ∃ s : G, s * (x₁ : G) * s⁻¹ = (x₁ : G)⁻¹ := by
  obtain ⟨e⟩ := D.centQuot_mcl S.pow₁ S.rho₁
  have hout := outer_card_of_equiv_mcl e
  have hσ : ∃ σ : MulAut (CentQuot (x₁ : G)), σ ∉ inner (CentQuot (x₁ : G)) := by
    by_contra hall
    push_neg at hall
    have hsub : Subsingleton (Outer (CentQuot (x₁ : G))) := by
      refine ⟨fun a b => ?_⟩
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b => exact QuotientGroup.eq.2 (hall _)
    have := Nat.card_of_subsingleton (1 : Outer (CentQuot (x₁ : G)))
    omega
  obtain ⟨σ, hσout⟩ := hσ
  obtain ⟨n, hn⟩ := D.normQuotAut_surjective S.pow₁ S.rho₁ σ
  have hx3G : (x₁ : G) ^ 3 = 1 := by
    have := congrArg Subtype.val S.pow₁
    simpa using this
  have hx1G : (x₁ : G) ≠ 1 := by
    intro h
    have : x₁ = 1 := Subtype.ext h
    have hρ := S.rho₁
    rw [this, map_one] at hρ
    exact (by decide : (1 : Perm (Fin 11)) ≠ x1p) hρ
  have hnC : (n : G) ∉ centralizer ({(x₁ : G)} : Set G) := by
    intro hc
    apply hσout
    have : σ = MulAut.conj (QuotientGroup.mk (⟨(n : G), hc⟩ :
        ↥(centralizer ({(x₁ : G)} : Set G))) : CentQuot (x₁ : G)) := by
      rw [← hn]
      ext q
      induction q using QuotientGroup.induction_on with
      | H m =>
        rw [normQuotAut_mk, MulAut.conj_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv,
          ← QuotientGroup.mk_mul]
        rfl
    rw [this]
    exact ⟨_, rfl⟩
  refine ⟨(n : G), ?_⟩
  rcases conj_eq_or_inv hx3G hx1G n.2 with h | h
  · exact absurd (mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 h)) hnC
  · exact h

theorem orderOf_x1x2 {G : Type} [Group G] [Finite G] {t : G}
    {ρ : ↥(centralizer ({t} : Set G)) →* Perm (Fin 11)}
    {x₁ x₂ x₃ : ↥(centralizer ({t} : Set G))} (D : LyData G t ρ) (S : LyStd ρ x₁ x₂ x₃) :
    orderOf ((x₁ : G) * (x₂ : G)) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hc12 : x₂ * x₁ = x₁ * x₂ := D.cover.commute_of_rho_commute_pow_three S.pow₁
    (by rw [S.rho₁, S.rho₂]; exact disjoint_x1p_x2p.commute.symm)
  have h3 : (x₁ * x₂) ^ 3 = 1 := by
    rw [Commute.mul_pow (show Commute x₁ x₂ from hc12.symm), S.pow₁, S.pow₂, one_mul]
  have h1 : x₁ * x₂ ≠ 1 := fun h => by
    have := congrArg ρ h
    rw [map_mul, S.rho₁, S.rho₂, map_one] at this
    exact (by decide : x1p * x2p ≠ 1) this
  have h := orderOf_eq_prime h3 h1
  rw [← Subgroup.orderOf_coe] at h
  simpa using h

theorem exists_inverter_y12 {G : Type} [Group G] [Finite G] {t : G}
    {ρ : ↥(centralizer ({t} : Set G)) →* Perm (Fin 11)}
    {x₁ x₂ x₃ : ↥(centralizer ({t} : Set G))} (D : LyData G t ρ) (S : LyStd ρ x₁ x₂ x₃) :
    ∃ s : G, s * ((x₁ : G) * (x₂ : G)) * s⁻¹ = ((x₁ : G) * (x₂ : G))⁻¹ := by
  have hc12 : x₂ * x₁ = x₁ * x₂ := D.cover.commute_of_rho_commute_pow_three S.pow₁
    (by rw [S.rho₁, S.rho₂]; exact disjoint_x1p_x2p.commute.symm)
  have h3 : (x₁ * x₂) ^ 3 = 1 := by
    rw [Commute.mul_pow (show Commute x₁ x₂ from hc12.symm), S.pow₁, S.pow₂, one_mul]
  have h3' : (x₁ * x₂)⁻¹ ^ 3 = 1 := by rw [inv_pow, h3, inv_one]
  have hct : (ρ (x₁ * x₂)).cycleType = (ρ (x₁ * x₂)⁻¹).cycleType := by
    rw [map_mul, S.rho₁, S.rho₂, map_inv, map_mul, S.rho₁, S.rho₂]
    show (x1p * x2p).cycleType = (x1p * x2p)⁻¹.cycleType
    rw [Equiv.Perm.cycleType_inv]
  have hj := D.cover.isConj_of_cycleType_eq h3 h3' hct
  obtain ⟨c, hc⟩ := isConj_iff.1 hj
  refine ⟨(c : G), ?_⟩
  have := congrArg Subtype.val hc
  simpa using this

end CFSG.LeanEval.Ore.LyR3
