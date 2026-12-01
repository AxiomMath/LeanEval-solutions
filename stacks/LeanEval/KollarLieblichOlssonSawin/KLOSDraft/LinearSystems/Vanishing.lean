module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# Vanishing at a point of the sections of a Cartier divisor

Let `X` be a normal integral locally noetherian scheme, `D` a divisor that is Cartier at `z`
(`IsCartierAt D z`, witnessed by `u`). For `f ∈ L(D)`, the point `z` lies in the support of the
effective divisor `div f + D` iff `f u` lies in the maximal ideal of the local ring `𝒪_{X,z}`
(`mem_supp_iff_exists_mem_maximalIdeal`). Consequently the set of `f ∈ L(D)` with
`Z ⊆ Supp(div f + D)` is a subspace (`definableSubmodule`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem mem_supp_iff (E : Div X) (z : X) :
    z ∈ E.supp ↔ ∃ y : CodimOne X, E y ≠ 0 ∧ z ∈ closure {y.1} := by
  simp [Div.supp]

theorem algebraMap_stalk_injective (z : X) :
    Function.Injective (algebraMap (X.presheaf.stalk z) X.functionField) :=
  Scheme.stalkSpecializes_injective _

section

variable {D : Div X} {z : X} {u : X.functionField} (hu0 : u ≠ 0)
  (hu : ∀ y : CodimOne X, z ∈ closure {y.1} → X.ord u y.1 = D y)
  {f : X.functionField} (hf0 : f ≠ 0) (hf : Div.IsEffective (divisorOf f + D))
include hu0 hu hf0 hf

theorem ord_mul_eq (y : CodimOne X) (hy : z ∈ closure {y.1}) :
    X.ord (f * u) y.1 = (divisorOf f + D) y := by
  rw [Scheme.ord_mul hf0 hu0, hu y hy]
  rfl

theorem mul_mem_range_stalk :
    f * u ∈ (algebraMap (X.presheaf.stalk z) X.functionField).range := by
  refine Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord z (mul_ne_zero hf0 hu0) ?_
  intro y hy hyz
  have := ord_mul_eq hu0 hu hf0 hf ⟨y, hy⟩ (specializes_iff_mem_closure.1 hyz)
  have h2 := hf ⟨y, hy⟩
  change X.ord (f * u) y = _ at this
  omega

theorem mem_supp_iff_exists_mem_maximalIdeal :
    z ∈ (divisorOf f + D).supp ↔ ∃ c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z),
      algebraMap (X.presheaf.stalk z) X.functionField c = f * u := by
  have hw0 : f * u ≠ 0 := mul_ne_zero hf0 hu0
  rw [mem_supp_iff]
  constructor
  · rintro ⟨y, hy, hzy⟩
    obtain ⟨c, hc⟩ := mul_mem_range_stalk hu0 hu hf0 hf
    refine ⟨c, ?_, hc⟩
    by_contra hcm
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hcm
    have h : y.1 ⤳ z := specializes_iff_mem_closure.2 hzy
    have hcy : IsUnit (X.presheaf.stalkSpecializes h c) := hcm.map (X.presheaf.stalkSpecializes h).hom
    obtain ⟨v, hv⟩ := hcy.exists_right_inv
    have e1 : algebraMap (X.presheaf.stalk y.1) X.functionField (X.presheaf.stalkSpecializes h c) =
        f * u := by rw [Scheme.algebraMap_stalkSpecializes, hc]
    have e2 : algebraMap (X.presheaf.stalk y.1) X.functionField v = (f * u)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← e1, ← map_mul, hv, map_one]
    have a1 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hw0).1 ⟨_, e1⟩
    have a2 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 (inv_ne_zero hw0)).1 ⟨_, e2⟩
    rw [ord_inv hw0] at a2
    have := ord_mul_eq hu0 hu hf0 hf y hzy
    apply hy
    omega
  · rintro ⟨c, hcm, hc⟩
    by_contra hno
    push Not at hno
    have hw : ∀ y : X, coheight y = 1 → y ⤳ z → 0 ≤ X.ord (f * u)⁻¹ y := by
      intro y hy hyz
      have h1 := hno ⟨y, hy⟩
      have h2 := ord_mul_eq hu0 hu hf0 hf ⟨y, hy⟩ (specializes_iff_mem_closure.1 hyz)
      by_cases hE : (divisorOf f + D) ⟨y, hy⟩ = 0
      · rw [ord_inv hw0]
        change X.ord (f * u) y = _ at h2
        omega
      · exact absurd (specializes_iff_mem_closure.1 hyz) (h1 hE)
    obtain ⟨c', hc'⟩ := Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord z
      (inv_ne_zero hw0) hw
    have : c * c' = 1 := by
      apply algebraMap_stalk_injective
      rw [map_mul, hc, hc', map_one]
      exact mul_inv_cancel₀ hw0
    exact (IsLocalRing.mem_maximalIdeal _).1 hcm (IsUnit.of_mul_eq_one _ this)

end

/-- If `D` is Cartier at `z`, the property "`z` lies in the support of `div f + D`" is closed under
sums of sections. -/
theorem mem_supp_add {D : Div X} {z : X} (hz : IsCartierAt D z) {f g : X.functionField}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hfg0 : f + g ≠ 0)
    (hf : Div.IsEffective (divisorOf f + D)) (hg : Div.IsEffective (divisorOf g + D))
    (hfg : Div.IsEffective (divisorOf (f + g) + D))
    (h1 : z ∈ (divisorOf f + D).supp) (h2 : z ∈ (divisorOf g + D).supp) :
    z ∈ (divisorOf (f + g) + D).supp := by
  obtain ⟨u, hu0, hu⟩ := hz
  obtain ⟨c, hc, hcf⟩ := (mem_supp_iff_exists_mem_maximalIdeal hu0 hu hf0 hf).1 h1
  obtain ⟨c', hc', hcg⟩ := (mem_supp_iff_exists_mem_maximalIdeal hu0 hu hg0 hg).1 h2
  refine (mem_supp_iff_exists_mem_maximalIdeal hu0 hu hfg0 hfg).2 ⟨c + c', add_mem hc hc', ?_⟩
  rw [map_add, hcf, hcg, add_mul]

section Definable

variable (κ : Type u) [Field κ] [Algebra κ X.functionField] (hκ : IsConstantField X κ)

/-- For `D` Cartier everywhere, the sections `f ∈ L(D)` with `Z ⊆ Supp(div f + D)` form a subspace. -/
def definableSubmodule (D : Div X) (hD : ∀ z, IsCartierAt D z) (Z : Set X) :
    Submodule κ (L κ D) where
  carrier := {f | f = 0 ∨ Z ⊆ (divisorOf (f : X.functionField) + D).supp}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro f g hf hg
    by_cases hf0 : f = 0
    · simpa [hf0] using hg
    by_cases hg0 : g = 0
    · simpa [hg0] using hf
    by_cases hfg : f + g = 0
    · exact Or.inl hfg
    right
    intro z hz
    have hf' := (hf.resolve_left hf0) hz
    have hg' := (hg.resolve_left hg0) hz
    have hmem : (f + g : L κ D) ≠ 0 := hfg
    have hs : Div.IsEffective (divisorOf ((f + g : L κ D) : X.functionField) + D) :=
      isEffective_divisorOf_add κ hκ D _ hmem
    simp only [Submodule.coe_add] at hs ⊢
    exact mem_supp_add (hD z) (fun h => hf0 (Subtype.ext h)) (fun h => hg0 (Subtype.ext h))
      (fun h => hfg (Subtype.ext (by simpa using h)))
      (isEffective_divisorOf_add κ hκ D f (fun h => hf0 h)) (isEffective_divisorOf_add κ hκ D g hg0) hs hf' hg'
  smul_mem' := by
    intro c f hf
    by_cases hc : c = 0
    · simp [hc]
    by_cases hf0 : f = 0
    · simp [hf0]
    right
    simp only [Submodule.coe_smul]
    rw [divisorOf_smul κ hκ hc]
    exact hf.resolve_left hf0

end Definable

end KLOS

end
