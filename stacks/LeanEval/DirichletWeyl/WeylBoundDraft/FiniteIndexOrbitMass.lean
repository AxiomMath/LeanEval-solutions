module

public import Mathlib.MeasureTheory.Group.FundamentalDomain

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteIndexOrbitMass
open Set MeasureTheory
open scoped Pointwise ENNReal
variable {G X : Type*} [Group G] [MulAction G X]

/-- A set with disjoint H-translates meets each G-orbit at most [G:H] times. -/
theorem orbit_sum_le (H : Subgroup G) [H.FiniteIndex] {S : Set X}
    (hd : ∀ h : H, h ≠ 1 → Disjoint (h • S) S)
    (f : X → ℝ≥0∞) (hf : ∀ g : G, ∀ z, f (g • z) = f z) (z : X) :
    (∑' g : G, S.indicator f (g • z)) ≤ H.index * f z := by
  classical
  let Q : G → G ⧸ H := fun g => QuotientGroup.mk g⁻¹
  let A : Set G := {g | g • z ∈ S}
  have hinj : Set.InjOn Q A := by
    intro a ha b hb he
    have hm : a*b⁻¹ ∈ H := by
      have h := QuotientGroup.eq.mp he
      simpa only [inv_inv] using h
    have hab : (⟨a*b⁻¹,hm⟩ : H) = 1 := by
      by_contra hn
      exact Set.disjoint_left.mp (hd _ hn) ⟨b • z,hb,by simp [mul_smul]⟩ ha
    have he' : a*b⁻¹ = 1 := congrArg Subtype.val hab
    exact mul_inv_eq_one.mp he'
  have hfin : A.Finite := Set.Finite.of_injOn (Set.mapsTo_univ Q A) hinj (Set.toFinite _)
  let s := hfin.toFinset
  have hcard : s.card ≤ H.index := by
    let : Fintype (G ⧸ H) := Fintype.ofFinite _
    calc
      s.card = (s.image Q).card := (Finset.card_image_of_injOn (fun a ha b hb he =>
        hinj (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) he)).symm
      _ ≤ Fintype.card (G ⧸ H) := Finset.card_le_univ _
      _ = H.index := by rw [Subgroup.index, Nat.card_eq_fintype_card]
  rw [tsum_eq_sum (s := s) (fun g hg => Set.indicator_of_notMem
    (show g • z ∉ S from fun h => hg (hfin.mem_toFinset.mpr h)) f)]
  calc
    (∑ g ∈ s, S.indicator f (g • z)) = s.card * f z := by
      calc
        _ = ∑ g ∈ s, f z := Finset.sum_congr rfl (fun g hg => by
          rw [Set.indicator_of_mem (show g • z ∈ S from hfin.mem_toFinset.mp hg),hf g z])
        _ = _ := by simp
    _ ≤ H.index * f z := mul_le_mul' (by exact_mod_cast hcard) le_rfl

/-- A finite-index disjointness argument controls global noncompact mass by quotient mass. -/
theorem lintegral_le [Countable G] [MeasurableSpace X] [MeasurableConstSMul G X]
    {μ : Measure X} [SMulInvariantMeasure G X μ]
    (H : Subgroup G) [H.FiniteIndex] {D S : Set X}
    (hD : IsFundamentalDomain G D μ) (hS : MeasurableSet S)
    (hd : ∀ h : H, h ≠ 1 → Disjoint (h • S) S)
    (f : X → ℝ≥0∞) (hfm : Measurable f) (hf : ∀ g : G, ∀ z, f (g • z) = f z) :
    (∫⁻ z in S, f z ∂μ) ≤ H.index * ∫⁻ z in D, f z ∂μ := by
  have hp := hD.lintegral_eq_tsum'' (S.indicator f)
  rw [lintegral_indicator hS] at hp
  have hm (g : G) : Measurable (fun z : X => S.indicator f (g • z)) :=
    (hfm.indicator hS).comp (measurable_const_smul g)
  rw [hp,← lintegral_tsum (fun g => (hm g).aemeasurable),← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono (orbit_sum_le H hd f hf)

end DirichletWeylBound.FiniteIndexOrbitMass
