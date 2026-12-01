module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Conic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

set_option maxSynthPendingDepth 3

/-!
# Abhyankar, step 1: "undefined" produces a two-sided pole (node N1)

If no place of `F` lies inside `R`, then `F ∩ R` is not a valuation ring of `F` (it would be a proper
one containing `k`, hence a place inside `R`; and `F ⊆ R` is impossible since `F ↪ κ(R)` is algebraic
over `k`).  So there is `t ∈ F` with `t ∉ R` and `t⁻¹ ∉ R`: the rational map `Spec R ⇢ C` is given,
after composing with `t : C → ℙ¹`, by a pencil `a/b` with `a, b` non-units.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

/-- **N1.** If no place of `F` is contained in `R`, some `t ∈ F` has `t ∉ R` and `t⁻¹ ∉ R`.
Proof: otherwise `F ∩ R` is a valuation subring of `F` containing `k` (`∀ g ≠ 0, g ∈ R ∨ g⁻¹ ∈ R`);
if it is proper it contradicts `hundef`; if it is `F` then `F ↪ κ(R)` (a field inside `R` meets `𝔪`
trivially), so `F` is algebraic over `k` because `κ(R)` is finite over `k`, contradicting `trdeg = 1`.
Easy. -/
theorem exists_pole_pair {k : Type u} [Field k] {R : Type v} [CommRing R] [IsDomain R]
    [IsLocalRing R] [Algebra k R] [Module.Finite k (ResidueField R)]
    {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K]
    [IsScalarTower k R K] (F : IntermediateField k K) (h1 : Algebra.trdeg k F = 1)
    (hundef : ∀ V : ValuationSubring F, V ≠ ⊤ → (algebraMap k F).range ≤ V.toSubring →
      ¬ ∀ v ∈ V, algebraMap F K v ∈ Set.range (algebraMap R K)) :
    ∃ t ∈ F, t ∉ Set.range (algebraMap R K) ∧ t⁻¹ ∉ Set.range (algebraMap R K) := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let B : Subring F := (algebraMap R K).range.comap (algebraMap F K)
  have hmemB : ∀ x : F, x ∈ B ↔ algebraMap F K x ∈ Set.range (algebraMap R K) := fun x => Iff.rfl
  have hB : ∀ x : F, x ∈ B.carrier ∨ x⁻¹ ∈ B.carrier := by
    intro x
    by_cases hx : algebraMap F K x ∈ Set.range (algebraMap R K)
    · exact Or.inl ((hmemB x).2 hx)
    · refine Or.inr ((hmemB _).2 ?_)
      have := hcon (x : K) x.2 hx
      simpa using this
  let V : ValuationSubring F := ⟨B, hB⟩
  by_cases hV : V = ⊤
  · have hall : ∀ x : F, algebraMap F K x ∈ Set.range (algebraMap R K) := fun x => by
      have : x ∈ V := by rw [hV]; exact ValuationSubring.mem_top x
      exact (hmemB x).1 this
    -- `F` embeds in `κ(R)` over `k`, which is finite over `k`: `F` algebraic over `k`.
    let e : R ≃+* (algebraMap R K).range :=
      RingEquiv.ofBijective (algebraMap R K).rangeRestrict
        ⟨fun a b h => hinj (by simpa using congrArg Subtype.val h),
          (algebraMap R K).rangeRestrict_surjective⟩
    let φ₁ : F →+* (algebraMap R K).range :=
      RingHom.codRestrict (algebraMap F K) _ hall
    let ψ : F →ₐ[k] ResidueField R :=
      { toRingHom := (residue R).comp (e.symm.toRingHom.comp φ₁)
        commutes' := fun c => by
          have h1 : (algebraMap F K) (algebraMap k F c) = algebraMap R K (algebraMap k R c) := by
            rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
          have h2 : φ₁ (algebraMap k F c) = e (algebraMap k R c) := Subtype.ext h1
          show residue R (e.symm (φ₁ (algebraMap k F c))) = algebraMap k (ResidueField R) c
          rw [h2, e.symm_apply_apply]
          rfl }
    have hψ : Function.Injective ψ := (ψ : F →+* ResidueField R).injective
    haveI : Algebra.IsAlgebraic k (ResidueField R) := Algebra.IsAlgebraic.of_finite k _
    haveI : Algebra.IsAlgebraic k F := ⟨fun x =>
      (isAlgebraic_algHom_iff ψ hψ).1 (Algebra.IsAlgebraic.isAlgebraic (ψ x))⟩
    have h0 : Algebra.trdeg k F = 0 := trdeg_eq_zero
    rw [h1] at h0
    exact one_ne_zero h0
  · refine hundef V hV ?_ (fun v hv => (hmemB v).1 hv)
    rintro _ ⟨c, rfl⟩
    refine (hmemB _).2 ⟨algebraMap k R c, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]


end KLOS.Abh

end
