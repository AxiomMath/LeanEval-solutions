module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Index
public import CFSG.RankThree.OrthogonalInvolutions.Dickson
public import CFSG.ClassicalGroups.Orthogonal.CharTwoReflectGen
public import CFSG.ClassicalGroups.Orthogonal.RootGroupStabilizerFour

/-!
# Characteristic 2: `ker (Dickson) ≤ elementaryGroup` for `dim ≥ 6` with two orthogonal pairs
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
  CFSG.RankThree.OrthogonalInvolutions Module
open scoped commutatorElement

section EvenIndex

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V} [Finite K] [CharP K 2]

theorem ker_dickson_le_elementary (hQ : (polarBilin Q).Nondegenerate) {P₁ P₂ : HypPair Q}
    (h₁₂ : P₁.Orth P₂) (h6 : 6 ≤ finrank K V) :
    ∀ g : TauCeti.QuadraticMap.orthogonalGroup Q, dicksonHom Q hQ g = 1 →
      (g : V ≃ₗ[K] V) ∈ elementaryGroup Q := by
  classical
  set O := TauCeti.QuadraticMap.orthogonalGroup Q with hO
  set E := elementaryGroup Q with hE
  set E' : Subgroup O := E.subgroupOf O with hE'
  have hE'n : E'.Normal := elementaryGroup_subgroupOf_normal Q
  have hEΩ : E ≤ omegaGroup Q hQ := elementaryGroup_le_omegaGroup hQ
  have hΦ1 : E' ≤ (dicksonHom Q hQ).ker := by
    intro x hx
    rw [dicksonHom_ker]
    exact Subgroup.mem_subgroupOf.2 (hEΩ (Subgroup.mem_subgroupOf.1 hx))
  set π : O →* O ⧸ E' := QuotientGroup.mk' E' with hπ
  let Ψ : O ⧸ E' →* Multiplicative (ZMod 2) := QuotientGroup.lift E' (dicksonHom Q hQ) hΦ1
  have hΨ : ∀ g : O, Ψ (π g) = dicksonHom Q hQ g := fun g => rfl
  -- a reference vector of norm 1
  set v₁ : V := P₁.e + (1 : K) • P₁.f with hv₁def
  have hv₁ : Q v₁ = 1 := CFSG.ClassicalInvolution.map_hypPair_add_smul P₁ 1
  have inv1 : Invertible (Q v₁) := invertibleOfNonzero (by rw [hv₁]; exact one_ne_zero)
  set a : O ⧸ E' := π (TauCeti.QuadraticMap.reflectionOrthogonal Q v₁) with ha
  have haa : a * a = 1 := by
    rw [ha, ← map_mul, TauCeti.QuadraticMap.reflectionOrthogonal_mul_self Q v₁, map_one]
  have hΨa : Ψ a = Multiplicative.ofAdd (1 : ZMod 2) := by
    rw [ha, hΨ, dicksonHom_apply, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
      finrank_commSpace_reflection hQ v₁]
    simp
  have hrefl : ∀ (v : V) (_ : Q v = 1),
      π ⟨reflect Q v, reflect_mem_orthogonalGroup Q v⟩ = a := by
    intro v hv
    have hv0 : Q v ≠ 0 := by rw [hv]; exact one_ne_zero
    have inv : Invertible (Q v) := invertibleOfNonzero hv0
    have hmem := reflect_mul_reflect_mem_of_eq_sq_mul hQ h₁₂ (a := v) (b := v₁)
      (by rw [hv₁]; exact one_ne_zero) (t := 1) one_ne_zero (by rw [hv, hv₁]; ring)
    have hrv : (⟨reflect Q v, reflect_mem_orthogonalGroup Q v⟩ : O) =
        TauCeti.QuadraticMap.reflectionOrthogonal Q v :=
      Subtype.ext (reflect_eq_reflection.trans (TauCeti.QuadraticMap.coe_reflectionOrthogonal Q v).symm)
    rw [hrv, ha, hπ, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      TauCeti.QuadraticMap.reflectionOrthogonal_inv, hE', Subgroup.mem_subgroupOf, Subgroup.coe_mul,
      TauCeti.QuadraticMap.coe_reflectionOrthogonal, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
      ← reflect_eq_reflection, ← reflect_eq_reflection]
    exact hmem
  have hgen : ∀ g : V ≃ₗ[K] V, g ∈ Subgroup.closure ((reflect Q) '' {v | Q v = 1}) →
      ∃ hg : g ∈ O, π ⟨g, hg⟩ = 1 ∨ π ⟨g, hg⟩ = a := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      exact ⟨reflect_mem_orthogonalGroup Q v, Or.inr (hrefl v hv)⟩
    | one => exact ⟨one_mem _, Or.inl (map_one π)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hxO, hx⟩ := hx
      obtain ⟨hyO, hy⟩ := hy
      refine ⟨mul_mem hxO hyO, ?_⟩
      have e : (⟨x * y, mul_mem hxO hyO⟩ : O) = ⟨x, hxO⟩ * ⟨y, hyO⟩ := rfl
      rw [e, map_mul]
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul a)
      · exact Or.inr (mul_one a)
      · exact Or.inl haa
    | inv x _ hx =>
      obtain ⟨hxO, hx⟩ := hx
      refine ⟨inv_mem hxO, ?_⟩
      have e : (⟨x⁻¹, inv_mem hxO⟩ : O) = (⟨x, hxO⟩ : O)⁻¹ := rfl
      rw [e, map_inv]
      rcases hx with hx | hx <;> rw [hx]
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_of_mul_eq_one_right haa)
  intro g hg
  have hclos : (g : V ≃ₗ[K] V) ∈ Subgroup.closure ((reflect Q) '' {v | Q v = 1}) := by
    rw [← orthogonalGroup_eq_closure_reflect_of_finite hQ h6]; exact g.2
  obtain ⟨hgO, hg'⟩ := hgen g hclos
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
    intro h
    have := Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm)
    exact one_ne_zero this
  rcases hg' with h1 | h1
  · exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h1)
  · exfalso
    have : Ψ (π ⟨g, hgO⟩) = 1 := by rw [hΨ]; exact hg
    rw [h1, hΨa] at this
    exact hne this

end EvenIndex

end CFSG.LeanEval.Ore.OmegaMinus
