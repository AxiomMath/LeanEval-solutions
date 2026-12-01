module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzCompletedStalkDepthCriterion
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureHeightOneCorrespondence
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# Cutting a subvariety by a (multiple of a) Cartier prime divisor drops the dimension by one
(helper for `interComps_height`, cluster P-deg)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pdeg

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem ord_eq_zero_of_isUnit {y : X} (hy : coheight y = 1) {σ : X.presheaf.stalk y}
    (hσ : IsUnit σ) :
    X.ord (algebraMap (X.presheaf.stalk y) X.functionField σ) y = 0 := by
  have hσ0 : σ ≠ 0 := hσ.ne_zero
  have h0 : algebraMap (X.presheaf.stalk y) X.functionField σ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hσ0
  have h1 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy h0).1 ⟨σ, rfl⟩
  have h0' : algebraMap (X.presheaf.stalk y) X.functionField ↑hσ.unit⁻¹ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (Units.ne_zero _)
  have h2 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy h0').1 ⟨_, rfl⟩
  have e : algebraMap (X.presheaf.stalk y) X.functionField ↑hσ.unit⁻¹ =
      (algebraMap (X.presheaf.stalk y) X.functionField σ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul]
    simp
  rw [e, KLOS.ord_inv h0] at h2
  omega

theorem isUnit_of_ord_eq_zero {y : X} (hy : coheight y = 1) {σ : X.presheaf.stalk y}
    (hσ : σ ≠ 0)
    (h : X.ord (algebraMap (X.presheaf.stalk y) X.functionField σ) y = 0) : IsUnit σ := by
  have h0 : algebraMap (X.presheaf.stalk y) X.functionField σ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hσ
  have h0' : (algebraMap (X.presheaf.stalk y) X.functionField σ)⁻¹ ≠ 0 := inv_ne_zero h0
  have h2 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy h0').2
    (by rw [KLOS.ord_inv h0, h]; exact le_refl _)
  obtain ⟨τ, hτ⟩ := h2
  refine isUnit_iff_exists_inv.2 ⟨τ, ?_⟩
  apply IsFractionRing.injective (X.presheaf.stalk y) X.functionField
  rw [map_mul, hτ, map_one, mul_inv_cancel₀ h0]

/-- Membership of `γ ∈ 𝒪_{X,w}` in a prime `P` iff its image in the localization (the stalk at the
corresponding generization) lies in the maximal ideal. -/
theorem stalkSpecializes_mem_maximalIdeal_iff {w : X} (P : PrimeSpectrum (X.presheaf.stalk w))
    (γ : X.presheaf.stalk w) :
    X.presheaf.stalkSpecializes (Stacks.Chow.specializes_fromSpecStalk w P) γ ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk (X.fromSpecStalk w P)) ↔ γ ∈ P.asIdeal := by
  letI : Algebra (X.presheaf.stalk w) (X.presheaf.stalk (X.fromSpecStalk w P)) :=
    (X.presheaf.stalkSpecializes (Stacks.Chow.specializes_fromSpecStalk w P)).hom.toAlgebra
  haveI := Stacks.Chow.isLocalization_stalk_of_specializes
    (Stacks.Chow.specializes_fromSpecStalk w P) P rfl
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk (X.fromSpecStalk w P))
    P.asIdeal γ

/-- A nonzero element of `𝒪_{X,w}` lying in a prime `Q` has non-zero order along a prime divisor
through `Q` (a minimal prime over `γ`, Krull's Hauptidealsatz). -/
theorem exists_codimOne_ord_ne_zero (w : X) {γ : X.presheaf.stalk w} (hγ : γ ≠ 0)
    (Q : PrimeSpectrum (X.presheaf.stalk w)) (hQ : γ ∈ Q.asIdeal) :
    ∃ y' : X, coheight y' = 1 ∧ y' ⤳ X.fromSpecStalk w Q ∧
      X.ord (algebraMap (X.presheaf.stalk w) X.functionField γ) y' ≠ 0 := by
  obtain ⟨P', hP'min, hP'Q⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {γ} ≤ Q.asIdeal from (Ideal.span_singleton_le_iff_mem _).2 hQ)
  haveI hP'prime : P'.IsPrime := hP'min.1.1
  have hle1 : P'.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP'min
  have hγP' : γ ∈ P' := hP'min.1.2 (Ideal.mem_span_singleton_self γ)
  have hbot : P' ≠ ⊥ := fun h => hγ (by simpa [h] using hγP')
  have hge1 : 1 ≤ P'.height := by
    rw [Order.one_le_iff_pos]
    exact pos_iff_ne_zero.2 fun h => hbot (Ideal.height_eq_zero_iff_eq_bot.1 h)
  have hh : P'.height = 1 := le_antisymm hle1 hge1
  set P : PrimeSpectrum (X.presheaf.stalk w) := ⟨P', hP'prime⟩ with hP
  have hcoh : coheight (X.fromSpecStalk w P) = 1 := by
    have := Stacks.Chow.coheight_fromSpecStalk_eq_height w P
    rw [this]; exact hh
  refine ⟨X.fromSpecStalk w P, hcoh, ?_, ?_⟩
  · exact ((PrimeSpectrum.le_iff_specializes P Q).1 hP'Q).map (X.fromSpecStalk w).continuous
  · intro h0
    have hsp := Stacks.Chow.specializes_fromSpecStalk w P
    have hσ0 : X.presheaf.stalkSpecializes hsp γ ≠ 0 := by
      intro h
      exact hγ (Scheme.stalkSpecializes_injective hsp (by simpa using h))
    have e : algebraMap (X.presheaf.stalk w) X.functionField γ =
        algebraMap (X.presheaf.stalk (X.fromSpecStalk w P)) X.functionField
          (X.presheaf.stalkSpecializes hsp γ) :=
      (Scheme.algebraMap_stalkSpecializes hsp γ).symm
    rw [e] at h0
    have hu := isUnit_of_ord_eq_zero hcoh hσ0 h0
    exact (IsLocalRing.mem_maximalIdeal _).1
      ((stalkSpecializes_mem_maximalIdeal_iff P γ).2 hγP') hu

section Alg

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- If the maximal ideal of a Noetherian local ring is minimal over `p + (γ)` for a prime `p` not
containing the non-unit `γ`, then `dim R/p = 1` (Krull's Hauptidealsatz in `R/p`). -/
theorem ringKrullDim_quotient_eq_one (p : Ideal R) [p.IsPrime] (γ : R) (hγp : γ ∉ p)
    (hγm : γ ∈ IsLocalRing.maximalIdeal R)
    (hmin : ∀ Q : Ideal R, Q.IsPrime → p ⊔ Ideal.span {γ} ≤ Q → Q = IsLocalRing.maximalIdeal R) :
    ringKrullDim (R ⧸ p) = 1 := by
  haveI : IsLocalRing (R ⧸ p) := .of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hmem : IsLocalRing.maximalIdeal R ∈ (p ⊔ Ideal.span {γ}).minimalPrimes := by
    refine ⟨⟨inferInstance, sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).2 hγm)⟩, ?_⟩
    · exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
    · intro Q hQ hQm
      have := hmin Q hQ.1 hQ.2
      exact this ▸ le_rfl
  have h1 := Ideal.map_height_le_one_of_mem_minimalPrimes hmem
  rw [IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
    Ideal.Quotient.mk_surjective] at h1
  haveI : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have hd : ((IsLocalRing.maximalIdeal (R ⧸ p)).height : WithBot ℕ∞) = ringKrullDim (R ⧸ p) :=
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim
  rw [← hd]
  have hne : IsLocalRing.maximalIdeal (R ⧸ p) ≠ ⊥ := by
    intro h
    have hmem : Ideal.Quotient.mk p γ ∈ IsLocalRing.maximalIdeal (R ⧸ p) := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk p)
        Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ hγm
    rw [h] at hmem
    exact hγp (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using hmem))
  have h0 : (IsLocalRing.maximalIdeal (R ⧸ p)).height ≠ 0 := fun h =>
    hne (Ideal.height_eq_zero_iff_eq_bot.1 h)
  have : (IsLocalRing.maximalIdeal (R ⧸ p)).height = 1 :=
    le_antisymm h1 (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0))
  rw [this]; rfl

end Alg

section Geom

/-- **Cutting by a Cartier prime divisor.**  `w` is a point of `X`, `y` a codimension-one point
specializing to `w` such that `N [y]` is principal near `w` (given by `g`), `z` a generization of
`w` not lying on `closure y`, and `w` is a generic point of a component of
`closure z ∩ closure y`.  Then `dim closure z = dim closure w + 1`. -/
theorem dimClosureAt_succ_of_cartier_cut (k : Type u) [Field k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (w z y : X) (hy : coheight y = 1) (N : ℕ) (hN : 0 < N)
    (hg : ∃ g : X.functionField, g ≠ 0 ∧ ∀ y' : X, coheight y' = 1 → y' ⤳ w →
        X.ord g y' = if y' = y then (N : ℤ) else 0)
    (hzw : z ⤳ w) (hyw : y ⤳ w) (hzy : ¬ y ⤳ z)
    (hmax : ∀ v : X, v ⤳ w → z ⤳ v → y ⤳ v → v = w) :
    Stacks.Algebraization.dimClosureAt X w + 1 = Stacks.Algebraization.dimClosureAt X z := by
  classical
  obtain ⟨g, hg0, hgord⟩ := hg
  obtain ⟨γ, hγ⟩ := Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord w hg0
    (fun y' hy' hyw' => by
      rw [hgord y' hy' hyw']; split_ifs <;> omega)
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    apply hg0
    rw [← hγ]; simp
  obtain ⟨p, hp⟩ := Stacks.Chow.exists_fromSpecStalk_eq hzw
  have hQy : ∀ Q : PrimeSpectrum (X.presheaf.stalk w), γ ∈ Q.asIdeal →
      y ⤳ X.fromSpecStalk w Q := by
    intro Q hQ
    obtain ⟨y', hy'c, hy'Q, hord⟩ := exists_codimOne_ord_ne_zero w hγ0 Q hQ
    have hy'w : y' ⤳ w := hy'Q.trans (Stacks.Chow.specializes_fromSpecStalk w Q)
    rw [hγ, hgord y' hy'c hy'w] at hord
    by_cases h : y' = y
    · rw [← h]; exact hy'Q
    · simp [h] at hord
  have hγp : γ ∉ p.asIdeal := by
    intro h
    have := hQy p h
    rw [hp] at this
    exact hzy this
  have hγm : γ ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk w) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := ord_eq_zero_of_isUnit hy (σ := X.presheaf.stalkSpecializes hyw γ) (hu.map _)
    rw [Scheme.algebraMap_stalkSpecializes hyw, hγ, hgord y hy hyw] at this
    simp at this
    omega
  have hdim : ringKrullDim (X.presheaf.stalk w ⧸ p.asIdeal) = 1 := by
    refine ringKrullDim_quotient_eq_one p.asIdeal γ hγp hγm ?_
    intro Q hQ hle
    let Q' : PrimeSpectrum (X.presheaf.stalk w) := ⟨Q, hQ⟩
    have hγQ : γ ∈ Q := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self γ))
    have hpQ : p.asIdeal ≤ Q := le_trans le_sup_left hle
    have h1 : z ⤳ X.fromSpecStalk w Q' := by
      rw [← hp]
      exact ((PrimeSpectrum.le_iff_specializes _ _).1 hpQ).map (X.fromSpecStalk w).continuous
    have h2 := hQy Q' hγQ
    have h3 := Stacks.Chow.specializes_fromSpecStalk w Q'
    have h4 := hmax _ h3 h1 h2
    have h5 : X.fromSpecStalk w Q' = X.fromSpecStalk w (IsLocalRing.closedPoint (X.presheaf.stalk w)) := by
      rw [h4, Scheme.fromSpecStalk_closedPoint]
    have h6 := (X.fromSpecStalk w).isEmbedding.injective h5
    exact congrArg PrimeSpectrum.asIdeal h6
  have key := Stacks.Algebraization.ringKrullDim_quotient_add_dimClosureAt k f w p
  rw [hdim, hp] at key
  rw [← key, add_comm]

end Geom

end KLOS.Pdeg

end
