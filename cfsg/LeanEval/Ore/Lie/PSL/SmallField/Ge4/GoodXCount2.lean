module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.GoodXCount

/-!
The coprime product step and the induction: for every `f ≠ 0` and every functional `ℓ` nonzero on
`ker f(T)`, each fibre of `ℓ` meets the vectors of exact annihilator `f` in a `≤ 1/(|K|-1)`
proportion.
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V] [Fintype K]

theorem Mset_mul_card (T : Module.End K V) {f g : K[X]} (hfg : IsCoprime f g) (P : V → Prop) :
    ((Mset T (f * g)).filter P).card =
      ((Mset T f ×ˢ Mset T g).filter (fun z => P (z.1 + z.2))).card := by
  symm
  refine Finset.card_bij (fun z _ => z.1 + z.2) ?_ ?_ ?_
  · rintro ⟨y₁, y₂⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, mem_Mset] at hz ⊢
    exact ⟨(isExact_mul T hfg hz.1.1.1 hz.1.2.1).2 hz.1, hz.2⟩
  · rintro ⟨y₁, y₂⟩ hz ⟨z₁, z₂⟩ hz' heq
    simp only [Finset.mem_filter, Finset.mem_product, mem_Mset] at hz hz'
    simp only at heq
    have hd := Polynomial.disjoint_ker_aeval_of_isCoprime T hfg
    have e : y₁ - z₁ = z₂ - y₂ := by linear_combination (norm := module) heq
    have h0 : y₁ - z₁ = 0 := by
      refine Submodule.disjoint_def.1 hd _ ?_ ?_
      · rw [LinearMap.mem_ker, map_sub, hz.1.1.1, hz'.1.1.1, sub_zero]
      · rw [e, LinearMap.mem_ker, map_sub, hz.1.2.1, hz'.1.2.1, sub_zero]
    have h1 : y₁ = z₁ := sub_eq_zero.1 h0
    subst h1
    have : y₂ = z₂ := by simpa using heq
    rw [this]
  · intro x hx
    simp only [Finset.mem_filter, mem_Mset] at hx
    have hk : x ∈ LinearMap.ker (aeval T f) ⊔ LinearMap.ker (aeval T g) := by
      rw [Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hfg]
      exact hx.1.1
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hk
    have := (isExact_mul T hfg hy₁ hy₂).1 hx.1
    exact ⟨(y₁, y₂), by simp [mem_Mset, this.1, this.2, hx.2], rfl⟩

theorem count_mul (T : Module.End K V) {f g : K[X]} (hfg : IsCoprime f g)
    (ihf : ∀ (ℓ : V →ₗ[K] K) (c : K), (∃ v, aeval T f v = 0 ∧ ℓ v ≠ 0) →
      (Fintype.card K - 1) * ((Mset T f).filter (fun x => ℓ x = c)).card ≤ (Mset T f).card)
    (ℓ : V →ₗ[K] K) (c : K) (hℓ : ∃ v, aeval T f v = 0 ∧ ℓ v ≠ 0) :
    (Fintype.card K - 1) * ((Mset T (f * g)).filter (fun x => ℓ x = c)).card ≤
      (Mset T (f * g)).card := by
  have htot := Mset_mul_card T hfg (fun _ => True)
  simp only [Finset.filter_true, Finset.card_product] at htot
  rw [htot, Mset_mul_card T hfg]
  have hsum : ((Mset T f ×ˢ Mset T g).filter (fun z => ℓ (z.1 + z.2) = c)).card =
      ∑ y₂ ∈ Mset T g, ((Mset T f).filter (fun y₁ => ℓ y₁ = c - ℓ y₂)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    simp only [map_add]
    congr 1
    exact propext ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  rw [hsum, Finset.mul_sum]
  calc ∑ y₂ ∈ Mset T g, (Fintype.card K - 1) *
        ((Mset T f).filter (fun y₁ => ℓ y₁ = c - ℓ y₂)).card
      ≤ ∑ y₂ ∈ Mset T g, (Mset T f).card :=
        Finset.sum_le_sum fun y₂ _ => ihf ℓ _ hℓ
    _ = (Mset T f).card * (Mset T g).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = _ := rfl

theorem exists_unit_aux (T : Module.End K V) {u : K[X]} (hu : IsUnit u) (ℓ : V →ₗ[K] K) :
    ¬ ∃ v, aeval T u v = 0 ∧ ℓ v ≠ 0 := by
  rintro ⟨v, hv, hl⟩
  obtain ⟨c, rfl⟩ := hu
  have := Module.End.ker_aeval_ring_hom'_unit_polynomial T c
  have hv' : v ∈ LinearMap.ker (aeval T (c : K[X])) := hv
  rw [this, Submodule.mem_bot] at hv'
  exact hl (by rw [hv', map_zero])

theorem count_all (T : Module.End K V) (f : K[X]) : f ≠ 0 →
    ∀ (ℓ : V →ₗ[K] K) (c : K), (∃ v, aeval T f v = 0 ∧ ℓ v ≠ 0) →
      (Fintype.card K - 1) * ((Mset T f).filter (fun x => ℓ x = c)).card ≤ (Mset T f).card := by
  refine UniqueFactorizationMonoid.induction_on_coprime f ?_ ?_ ?_ ?_
  · intro h; exact absurd rfl h
  · intro u hu _ ℓ c hℓ
    exact absurd hℓ (exists_unit_aux T hu ℓ)
  · intro p i hp _
    cases i with
    | zero =>
      intro ℓ c hℓ
      exact absurd hℓ (exists_unit_aux T (by simp) ℓ)
    | succ j => exact fun ℓ c hℓ => count_primePow T hp j ℓ c hℓ
  · intro x y hxy ihx ihy hne ℓ c hℓ
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hne
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hne
    have hc : IsCoprime x y := (isRelPrime_iff_isCoprime).1 hxy
    obtain ⟨v, hv, hlv⟩ := hℓ
    have hk : v ∈ LinearMap.ker (aeval T x) ⊔ LinearMap.ker (aeval T y) := by
      rw [Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hc]
      exact hv
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hk
    by_cases h1 : ℓ v₁ = 0
    · have h2 : ℓ v₂ ≠ 0 := by
        intro h2; apply hlv; rw [map_add, h1, h2, add_zero]
      rw [mul_comm x y]
      exact count_mul T hc.symm (ihy hy0) ℓ c ⟨v₂, hv₂, h2⟩
    · exact count_mul T hc (ihx hx0) ℓ c ⟨v₁, hv₁, h1⟩

end CFSG.LeanEval.Ore
