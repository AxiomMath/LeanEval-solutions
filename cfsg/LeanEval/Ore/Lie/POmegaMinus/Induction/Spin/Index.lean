module

public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex
import TauCeti.Algebra.Group.Units.Basic
public import CFSG.ClassicalGroups.Orthogonal.StatedOmegaElementary

/-!
# `ker (det, spinor norm) ≤ elementaryGroup` using only TWO orthogonal hyperbolic pairs
(adapted from `orthogonalGroup_index_four`, with `E ≤ [O,O]` as a hypothesis in place of `[O,O] = E`)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open TauCeti QuadraticMap CliffordAlgebra CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
  CFSG.ClassicalInvolution
open scoped commutatorElement

section Index

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V} [Finite K] [Invertible (2 : K)]

theorem ker_detSpinorNorm_le_elementary (hQ : (polarBilin Q).Nondegenerate) {P₁ P₂ : HypPair Q}
    (h₁₂ : P₁.Orth P₂)
    (hEc : elementaryGroup Q ≤ ⁅TauCeti.QuadraticMap.orthogonalGroup Q, TauCeti.QuadraticMap.orthogonalGroup Q⁆) :
    ∀ g : TauCeti.QuadraticMap.orthogonalGroup Q,
      detSpinorNorm (QuadraticMap.nondegenerate_polar_iff.mp hQ) g = 1 →
        (g : V ≃ₗ[K] V) ∈ elementaryGroup Q := by
  classical
  have h2 : (2 : K) ≠ 0 := (isUnit_of_invertible (2 : K)).ne_zero
  have : NeZero (2 : K) := ⟨h2⟩
  have hQ' : Q.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mp hQ
  set O := TauCeti.QuadraticMap.orthogonalGroup Q with hO
  set E := elementaryGroup Q with hE
  have hEO : E ≤ O := elementaryGroup_le_orthogonalGroup Q
  set E' : Subgroup O := E.subgroupOf O with hE'
  have hE'n : E'.Normal := elementaryGroup_subgroupOf_normal Q
  have hE'comm : E' ≤ commutator O := by
    intro x hx
    have hx' : (x : V ≃ₗ[K] V) ∈ ⁅O, O⁆ := hEc (Subgroup.mem_subgroupOf.1 hx)
    rw [← Subgroup.map_subtype_commutator] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    have : y = x := Subtype.ext hyx
    rwa [this] at hy
  set Φ := detSpinorNorm hQ' with hΦ
  have hΦ1 : E' ≤ Φ.ker := by
    have hc : commutator O ≤ Φ.ker := by
      rw [commutator_def, Subgroup.commutator_le]
      intro g₁ _ g₂ _
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm (Φ g₁) (Φ g₂))
    exact hE'comm.trans hc
  have hring : ringChar K ≠ 2 := by
    intro h
    apply h2
    have := (ringChar.spec K 2).2 (by rw [h])
    exact_mod_cast this
  obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare hring
  have hν0 : ν ≠ 0 := fun h => hν (by rw [h]; exact ⟨0, by simp⟩)
  set v₁ : V := P₁.e + (1 : K) • P₁.f with hv₁def
  set vν : V := P₁.e + ν • P₁.f with hvνdef
  have hv₁ : Q v₁ = 1 := map_hypPair_add_smul P₁ 1
  have hvν : Q vν = ν := map_hypPair_add_smul P₁ ν
  have inv1 : Invertible (Q v₁) := invertibleOfNonzero (by rw [hv₁]; exact one_ne_zero)
  have invν : Invertible (Q vν) := invertibleOfNonzero (by rw [hvν]; exact hν0)
  set s₁ : O := TauCeti.QuadraticMap.reflectionOrthogonal Q v₁ with hs₁def
  set sν : O := TauCeti.QuadraticMap.reflectionOrthogonal Q vν with hsνdef
  have hs₁ : s₁ * s₁ = 1 := TauCeti.QuadraticMap.reflectionOrthogonal_mul_self Q v₁
  have hsν : sν * sν = 1 := TauCeti.QuadraticMap.reflectionOrthogonal_mul_self Q vν
  set π : O →* O ⧸ E' := QuotientGroup.mk' E' with hπ
  set a : O ⧸ E' := π s₁ with ha
  set b : O ⧸ E' := π sν with hb
  have haa : a * a = 1 := by rw [ha, ← map_mul, hs₁, map_one]
  have hbb : b * b = 1 := by rw [hb, ← map_mul, hsν, map_one]
  have hab : a * b = b * a := by
    have hc : ⁅(s₁ : V ≃ₗ[K] V), (sν : V ≃ₗ[K] V)⁆ ∈ E := by
      have := commutatorElement_reflect_mem hQ h₁₂ v₁ vν
      rwa [← coe_reflectionOrthogonal_eq_reflect v₁, ← coe_reflectionOrthogonal_eq_reflect vν]
        at this
    have hc' : ⁅s₁, sν⁆ ∈ E' := by
      rw [hE', Subgroup.mem_subgroupOf]
      simpa [commutatorElement_def] using hc
    have h1 : π ⁅s₁, sν⁆ = 1 := (QuotientGroup.eq_one_iff _).2 hc'
    rw [map_commutatorElement] at h1
    exact (commutatorElement_eq_one_iff_mul_comm.1 h1)
  have hrefl : ∀ (v : V) [Invertible (Q v)],
      π (TauCeti.QuadraticMap.reflectionOrthogonal Q v) = a ∨
        π (TauCeti.QuadraticMap.reflectionOrthogonal Q v) = b := by
    intro v _
    have hv0 : Q v ≠ 0 := (isUnit_of_invertible (Q v)).ne_zero
    have hinv : (TauCeti.QuadraticMap.reflectionOrthogonal Q v)⁻¹ =
        TauCeti.QuadraticMap.reflectionOrthogonal Q v :=
      TauCeti.QuadraticMap.reflectionOrthogonal_inv Q v
    obtain ⟨t, ht, h | h⟩ := exists_sq_or_sq_mul_of_ne_zero hν hv0
    · left
      have hmem := reflect_mul_reflect_mem_of_eq_sq_mul hQ h₁₂ (a := v) (b := v₁)
        (by rw [hv₁]; exact one_ne_zero) ht (by rw [h, hv₁, mul_one])
      rw [ha, hπ, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, hinv,
        hE', Subgroup.mem_subgroupOf, Subgroup.coe_mul, coe_reflectionOrthogonal_eq_reflect v,
        hs₁def, coe_reflectionOrthogonal_eq_reflect v₁]
      exact hmem
    · right
      have hmem := reflect_mul_reflect_mem_of_eq_sq_mul hQ h₁₂ (a := v) (b := vν)
        (by rw [hvν]; exact hν0) ht (by rw [h, hvν])
      rw [hb, hπ, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, hinv,
        hE', Subgroup.mem_subgroupOf, Subgroup.coe_mul, coe_reflectionOrthogonal_eq_reflect v,
        hsνdef, coe_reflectionOrthogonal_eq_reflect vν]
      exact hmem
  have hgen : ∀ x : O ⧸ E', x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
    set H : Subgroup O := (Subgroup.closure ({a, b} : Set (O ⧸ E'))).comap π with hH
    have hHtop : H = ⊤ := by
      refine TauCeti.QuadraticMap.subgroup_eq_top_of_reflection_mem Q hQ' H ?_
      intro v _
      rw [hH, Subgroup.mem_comap]
      rcases hrefl v with h | h <;> rw [h] <;> exact Subgroup.subset_closure (by simp)
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg : g ∈ H := by rw [hHtop]; exact Subgroup.mem_top g
    exact eq_one_or_eq_or_eq_mul_of_mem_closure_pair haa hbb hab (Subgroup.mem_comap.1 hg)
  let Ψ : O ⧸ E' →* Kˣ × Multiplicative (SquareClassGroup K) := QuotientGroup.lift E' Φ hΦ1
  have hΨ : ∀ g : O, Ψ (π g) = Φ g := fun g => rfl
  have hu₁ : unitOfInvertible (Q v₁) = 1 := Units.ext (by simp [hv₁])
  have hΦs₁ : Φ s₁ = (-1, 1) := by
    rw [hs₁def, hΦ, detSpinorNorm_reflectionOrthogonal, hu₁, map_one]
  have hσν : squareClassHom (unitOfInvertible (Q vν)) ≠ 1 := by
    intro h
    have h1 : unitOfInvertible (Q vν) ∈ (squareClassHom (K := K)).ker := h
    rw [ker_squareClassHom, Subgroup.mem_square, ← isSquare_units_val_iff] at h1
    exact hν (by simpa [hvν] using h1)
  have hΦsν : Φ sν = (-1, squareClassHom (unitOfInvertible (Q vν))) := by
    rw [hsνdef, hΦ, detSpinorNorm_reflectionOrthogonal]
  have hneg : (-1 : Kˣ) ≠ 1 := by
    intro h
    apply h2
    have := congrArg (fun u : Kˣ => (u : K)) h
    simp only [Units.val_neg, Units.val_one] at this
    linear_combination -this
  have hΨa : Ψ a = (-1, 1) := by rw [ha, hΨ, hΦs₁]
  have hΨb : Ψ b = (-1, squareClassHom (unitOfInvertible (Q vν))) := by rw [hb, hΨ, hΦsν]
  have hΨab : Ψ (a * b) = (1, squareClassHom (unitOfInvertible (Q vν))) := by
    rw [map_mul, hΨa, hΨb]
    ext
    · simp
    · simp
  have hΨinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rcases hgen x with rfl | rfl | rfl | rfl
    · rfl
    · rw [hΨa] at hx
      exact absurd (congrArg Prod.fst hx) hneg
    · rw [hΨb] at hx
      exact absurd (congrArg Prod.fst hx) hneg
    · rw [hΨab] at hx
      exact absurd (congrArg Prod.snd hx) hσν
  intro g hg
  have : π g = 1 := hΨinj (by rw [hΨ, hg, map_one])
  exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 this)

end Index

end CFSG.LeanEval.Ore.OmegaMinus
