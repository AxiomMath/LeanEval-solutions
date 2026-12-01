module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

set_option maxSynthPendingDepth 3

/-!
# Two algebraically independent elements inside a generating set (field theory)
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.HP647.Leaf

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

theorem exists_two_algIndep_of_trdeg {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    (S : Set K) (h : 2 ≤ Algebra.trdeg k (adjoin k S)) :
    ∃ a ∈ S, ∃ b ∈ S, AlgebraicIndependent k ![a, b] := by
  set F := adjoin k S with hF
  set T : Set F := Subtype.val ⁻¹' S with hT
  have hTS : F.val '' T = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      exact ⟨⟨x, subset_adjoin k S hx⟩, hx, rfl⟩
  have htop : adjoin k T = ⊤ := by
    apply map_injective F.val
    rw [adjoin_map, hTS, ← hF]
    ext x
    simp only [mem_map, mem_top, true_and]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k T) F := by
    constructor
    intro x
    have hx : x ∈ adjoin k T := htop ▸ mem_top
    have hinst : Algebra.IsAlgebraic (Algebra.adjoin k T) (adjoin k T) := inferInstance
    have := hinst.isAlgebraic ⟨x, hx⟩
    let φ : ↥(adjoin k T) →ₐ[Algebra.adjoin k T] F :=
      { (adjoin k T).val.toRingHom with commutes' := fun r => rfl }
    exact (isAlgebraic_algHom_iff φ (adjoin k T).val.injective).2 this
  obtain ⟨t, htT, htb⟩ := exists_isTranscendenceBasis_subset (R := k) (A := F) T
  have hcard : (2 : Cardinal) ≤ Cardinal.mk t := by
    have e : Cardinal.mk t = Algebra.trdeg k F := by simpa using htb.lift_cardinalMk_eq_trdeg
    rwa [← e] at h
  obtain ⟨a, b, hab⟩ : ∃ a b : t, a ≠ b := by
    have : 1 < Cardinal.mk t := lt_of_lt_of_le (by norm_num) hcard
    exact Cardinal.one_lt_iff_nontrivial.1 this |>.exists_pair_ne
  have hind : AlgebraicIndependent k ![(a : F), (b : F)] := by
    have := htb.1.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab])
    convert this using 1
    funext i; fin_cases i <;> rfl
  refine ⟨(a : F), htT a.2, (b : F), htT b.2, ?_⟩
  have := hind.map' F.val.injective
  convert this using 1
  funext i; fin_cases i <;> rfl

end KLOS.HP647.Leaf

end
