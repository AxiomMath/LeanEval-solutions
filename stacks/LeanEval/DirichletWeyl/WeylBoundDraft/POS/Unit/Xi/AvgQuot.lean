module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

/-!
# Averages over finite-index quotients

Pure group theory used by `thetaU_eq_avg` (X5 A2): the average of a function over the (finite) image of a homomorphism
`ρ : X →* S` equals the average over `Y ⧸ K` when the function factors through a surjection `π : X →* Y` and is right
`K`-invariant.
-/

@[expose] public section

namespace DirichletWeylBound.POS.Unit.Xi

open scoped Classical

section
variable {X : Type*} [Group X]

/-- Summing a pulled-back function over `X ⧸ s` multiplies by the relative index. -/
theorem sum_quotientMapOfLE {s t : Subgroup X} (hst : s ≤ t) [s.FiniteIndex] [t.FiniteIndex]
    (f : X ⧸ t → ℂ) [Fintype (X ⧸ s)] [Fintype (X ⧸ t)] :
    ∑ x : X ⧸ s, f (Subgroup.quotientMapOfLE hst x) = (s.relIndex t : ℂ) * ∑ i : X ⧸ t, f i := by
  have : Finite (t ⧸ s.subgroupOf t) := by
    have : (s.subgroupOf t).FiniteIndex := inferInstance
    infer_instance
  letI : Fintype (t ⧸ s.subgroupOf t) := Fintype.ofFinite _
  rw [Fintype.sum_equiv (Subgroup.quotientEquivProdOfLE hst) (fun x => f (Subgroup.quotientMapOfLE hst x))
    (fun p => f p.1) (fun x => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Subgroup.relIndex, Subgroup.index]

/-- Averages of a right `t`-invariant function over `X ⧸ s` and `X ⧸ t` agree for `s ≤ t`. -/
theorem avg_quot_le {s t : Subgroup X} (hst : s ≤ t) [s.FiniteIndex] [t.FiniteIndex] (F : X → ℂ)
    (hF : ∀ x, ∀ h ∈ t, F (x * h) = F x) [Fintype (X ⧸ s)] [Fintype (X ⧸ t)] :
    (s.index : ℂ)⁻¹ * ∑ x : X ⧸ s, F (Quotient.out x) =
      (t.index : ℂ)⁻¹ * ∑ i : X ⧸ t, F (Quotient.out i) := by
  have hmk : ∀ a b : X, (QuotientGroup.mk a : X ⧸ t) = QuotientGroup.mk b → F a = F b := by
    intro a b hab
    have : a⁻¹ * b ∈ t := QuotientGroup.eq.mp hab
    have := hF a _ this
    simpa using this.symm
  have h1 : ∀ x : X ⧸ s, F (Quotient.out x) = F (Quotient.out (Subgroup.quotientMapOfLE hst x)) := by
    intro x
    refine hmk _ _ ?_
    have e1 : (QuotientGroup.mk (Quotient.out x) : X ⧸ s) = x := Quotient.out_eq' x
    have e2 : (QuotientGroup.mk (Quotient.out (Subgroup.quotientMapOfLE hst x)) : X ⧸ t) =
        Subgroup.quotientMapOfLE hst x := Quotient.out_eq' _
    rw [e2]
    conv_rhs => rw [← e1]
    rfl
  simp_rw [h1]
  rw [sum_quotientMapOfLE hst (fun i => F (Quotient.out i))]
  have hi : (s.index : ℂ) = (s.relIndex t : ℂ) * (t.index : ℂ) := by
    exact_mod_cast (Subgroup.relIndex_mul_index hst).symm
  have h0 : (s.relIndex t : ℂ) ≠ 0 := by
    exact_mod_cast Subgroup.FiniteIndex.index_ne_zero (H := s.subgroupOf t)
  have h0' : (t.index : ℂ) ≠ 0 := by exact_mod_cast Subgroup.FiniteIndex.index_ne_zero (H := t)
  rw [hi]
  field_simp

/-- Averages of a function that is right invariant under two finite-index subgroups. -/
theorem avg_quot_eq {s t : Subgroup X} [s.FiniteIndex] [t.FiniteIndex] (F : X → ℂ)
    (hs : ∀ x, ∀ h ∈ s, F (x * h) = F x) (ht : ∀ x, ∀ h ∈ t, F (x * h) = F x) :
    (s.index : ℂ)⁻¹ * ∑' x : X ⧸ s, F (Quotient.out x) =
      (t.index : ℂ)⁻¹ * ∑' i : X ⧸ t, F (Quotient.out i) := by
  haveI : Finite (X ⧸ s) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite (X ⧸ t) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite (X ⧸ (s ⊓ t)) := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (X ⧸ s) := Fintype.ofFinite _
  letI : Fintype (X ⧸ t) := Fintype.ofFinite _
  letI : Fintype (X ⧸ (s ⊓ t)) := Fintype.ofFinite _
  simp only [tsum_fintype]
  rw [← avg_quot_le (inf_le_left : s ⊓ t ≤ s) F hs, ← avg_quot_le (inf_le_right : s ⊓ t ≤ t) F ht]

end

section
variable {X Y S : Type*} [Group X] [Group Y] [Group S] [Finite S]

/-- **Average over the image of `ρ` as an average over `Y ⧸ K`.** -/
theorem avg_range_eq_avg_quot (ρ : X →* S) (π : X →* Y) (hπ : Function.Surjective π) (K : Subgroup Y)
    [K.FiniteIndex] (g : S → ℂ) (f : Y → ℂ) (hgf : ∀ x, g (ρ x) = f (π x))
    (hK : ∀ y, ∀ k ∈ K, f (y * k) = f y) :
    (Nat.card ρ.range : ℂ)⁻¹ * ∑' a : ρ.range, g a = (K.index : ℂ)⁻¹ * ∑' i : Y ⧸ K, f (Quotient.out i) := by
  set L : Subgroup X := K.comap π with hL
  haveI : L.FiniteIndex := ⟨by rw [hL, Subgroup.index_comap_of_surjective _ hπ]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  haveI : Finite ρ.range := inferInstance
  letI : Fintype ρ.range := Fintype.ofFinite _
  set M := ρ.ker with hM
  set F : X → ℂ := fun x => f (π x) with hF
  have hFL : ∀ x, ∀ h ∈ L, F (x * h) = F x := by
    intro x h hh
    simp only [hF, map_mul]
    exact hK _ _ hh
  have hFM : ∀ x, ∀ h ∈ M, F (x * h) = F x := by
    intro x h hh
    have e1 : F (x * h) = g (ρ (x * h)) := (hgf _).symm
    have e2 : F x = g (ρ x) := (hgf x).symm
    rw [e1, e2, map_mul, MonoidHom.mem_ker.mp hh, mul_one]
  have key := avg_quot_eq F hFM hFL
  -- step A: `X ⧸ L ≃ Y ⧸ K`
  haveI : Finite (X ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite (Y ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (X ⧸ L) := Fintype.ofFinite _
  letI : Fintype (Y ⧸ K) := Fintype.ofFinite _
  let φ : X ⧸ L → Y ⧸ K := Quotient.map' π (fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    have h' : π (a⁻¹ * b) ∈ K := h
    simpa using h')
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b
      induction a using QuotientGroup.induction_on with | _ a => ?_
      induction b using QuotientGroup.induction_on with | _ b => ?_
      intro h
      apply QuotientGroup.eq.mpr
      have := QuotientGroup.eq.mp h
      show π (a⁻¹ * b) ∈ K
      simpa using this
    · intro j
      induction j using QuotientGroup.induction_on with | _ y => ?_
      obtain ⟨x, rfl⟩ := hπ y
      exact ⟨QuotientGroup.mk x, rfl⟩
  have hL_idx : L.index = K.index := Subgroup.index_comap_of_surjective _ hπ
  have hA : ∑' i : X ⧸ L, F (Quotient.out i) = ∑' j : Y ⧸ K, f (Quotient.out j) := by
    simp only [tsum_fintype]
    refine Fintype.sum_equiv (Equiv.ofBijective φ hφ) _ _ fun i => ?_
    have e1 : (QuotientGroup.mk (π (Quotient.out i)) : Y ⧸ K) = φ i := by
      conv_rhs => rw [← Quotient.out_eq' i]
      rfl
    have e2 := QuotientGroup.eq.mp (e1.trans (Quotient.out_eq' (φ i)).symm)
    have := hK (π (Quotient.out i)) _ e2
    simp only [hF, Equiv.ofBijective_apply]
    rw [← this]
    simp
  -- step B: the range
  haveI : Finite (X ⧸ M) := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (X ⧸ M) := Fintype.ofFinite _
  have hB : ∑' a : ρ.range, g a = ∑' i : X ⧸ M, F (Quotient.out i) := by
    simp only [tsum_fintype]
    symm
    refine Fintype.sum_equiv ((QuotientGroup.quotientKerEquivRange ρ).toEquiv) _ _ fun i => ?_
    obtain ⟨x, hx⟩ : ∃ x, (QuotientGroup.mk x : X ⧸ M) = i := ⟨_, Quotient.out_eq' i⟩
    have h1 : F (Quotient.out i) = F x := by
      have e := QuotientGroup.eq.mp (hx.trans (Quotient.out_eq' i).symm)
      have := hFM x _ (by simpa using e)
      simpa using this
    rw [h1]
    have h2 : ((QuotientGroup.quotientKerEquivRange ρ).toEquiv i : S) = ρ x := by
      rw [← hx]; rfl
    show F x = g ((QuotientGroup.quotientKerEquivRange ρ).toEquiv i : S)
    rw [h2, hgf]
  have hcard : (Nat.card ρ.range : ℂ) = (M.index : ℂ) := by
    rw [hM, Subgroup.index_ker]
  rw [hcard, hB, key, hL_idx, hA]

end

section
variable {S : Type*} [Group S] [Finite S]

/-- Average over a product subgroup `G = A·B` (every element of `G` is a product): the average over `G` is the iterated
average over `A` and `B`. -/
theorem avg_decomp (G A B : Subgroup S) (hA : A ≤ G) (hB : B ≤ G)
    (hAB : ∀ h ∈ G, ∃ x ∈ A, ∃ y ∈ B, h = x * y) (f : S → ℂ) :
    (Nat.card G : ℂ)⁻¹ * ∑' h : G, f h =
      (Nat.card A : ℂ)⁻¹ * ∑' x : A, ((Nat.card B : ℂ)⁻¹ * ∑' y : B, f (x.1 * y.1)) := by
  letI : Fintype G := Fintype.ofFinite _
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  simp only [tsum_fintype, Nat.card_eq_fintype_card]
  set g : S → ℂ := fun h => (Fintype.card B : ℂ)⁻¹ * ∑ y : B, f (h * y.1) with hg
  have hBc : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hAc : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hGc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have step1 : ∑ h : G, f h.1 = ∑ h : G, g h.1 := by
    simp only [hg]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ y : B, ∑ h : G, f (h.1 * y.1) = ∑ h : G, f h.1 := by
      intro y
      exact Equiv.sum_comp (Equiv.mulRight (⟨y.1, hB y.2⟩ : G)) (fun h : G => f h.1)
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have gB : ∀ (h : S) (y : B), g (h * y.1) = g h := by
    intro h y
    simp only [hg]
    congr 1
    simp_rw [mul_assoc]
    exact Equiv.sum_comp (Equiv.mulLeft y) (fun y' : B => f (h * y'.1))
  have step2 : (Fintype.card A : ℂ) * ∑ h : G, g h.1 = (Fintype.card G : ℂ) * ∑ x : A, g x.1 := by
    have l : ∀ x : A, ∑ h : G, g (x.1 * h.1) = ∑ h : G, g h.1 := by
      intro x
      exact Equiv.sum_comp (Equiv.mulLeft (⟨x.1, hA x.2⟩ : G)) (fun h : G => g h.1)
    have r : ∀ h : G, ∑ x : A, g (x.1 * h.1) = ∑ x : A, g x.1 := by
      intro h
      obtain ⟨x', hx', y, hy, hxy⟩ := hAB h.1 h.2
      have : ∀ x : A, g (x.1 * h.1) = g (x.1 * x') := by
        intro x
        rw [hxy, ← mul_assoc]
        exact gB _ ⟨y, hy⟩
      simp_rw [this]
      exact Equiv.sum_comp (Equiv.mulRight (⟨x', hx'⟩ : A)) (fun x : A => g x.1)
    calc (Fintype.card A : ℂ) * ∑ h : G, g h.1 = ∑ x : A, ∑ h : G, g (x.1 * h.1) := by
          simp only [l, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ h : G, ∑ x : A, g (x.1 * h.1) := Finset.sum_comm
      _ = _ := by simp only [r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [step1]
  change (Fintype.card G : ℂ)⁻¹ * ∑ h : G, g h.1 = (Fintype.card A : ℂ)⁻¹ * ∑ x : A, g x.1
  field_simp
  linear_combination step2

end

section
variable {D S : Type*} [Group D] [Finite D] [Group S] [Finite S]

/-- Averaging over a finite group `D` of the pull-back along a hom equals averaging over the range. -/
theorem avg_hom_range (β : D →* S) (g : S → ℂ) :
    (Nat.card D : ℂ)⁻¹ * ∑' a : D, g (β a) = (Nat.card β.range : ℂ)⁻¹ * ∑' y : β.range, g y := by
  have h := avg_range_eq_avg_quot β (MonoidHom.id D) Function.surjective_id ⊥ g (fun a => g (β a))
    (fun x => rfl) (fun y k hk => by rw [(Subgroup.mem_bot.mp hk), mul_one])
  rw [h]
  letI : Fintype D := Fintype.ofFinite _
  letI : Fintype (D ⧸ (⊥ : Subgroup D)) := Fintype.ofFinite _
  simp only [Subgroup.index_bot]
  congr 1
  simp only [tsum_fintype]
  refine (Fintype.sum_equiv QuotientGroup.quotientBot.toEquiv (fun i => g (β (Quotient.out i)))
    (fun a => g (β a)) fun i => ?_).symm
  congr 2
  conv_rhs => rw [← Quotient.out_eq' i]
  rfl

end

end DirichletWeylBound.POS.Unit.Xi
