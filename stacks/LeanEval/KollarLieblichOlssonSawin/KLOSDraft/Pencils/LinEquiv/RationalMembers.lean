module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Assembly657.Bridges
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Rings
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Regular

set_option maxSynthPendingDepth 3

/-!
# Infinitely many `k`-rational members of a linear pencil (cluster P-lin)

For `F = k(t)` (`t` transcendental, `char k = 0` so `k` is infinite) and each `c ∈ k`, a prime divisor
`y` on which `t - c` has positive order is vertical with `F ∩ 𝒪_y ∩ 𝔪_y = (t - c)`, hence
`k`-rational, and distinct `c` give distinct places, so distinct members of `algTPencil F`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem transcendental_sub_alg {K : Type*} [Field K] [Algebra k K] {t : K}
    (ht : Transcendental k t) (c : k) : Transcendental k (t - algebraMap k K c) := by
  intro h
  apply ht
  have := h.add (isAlgebraic_algebraMap (R := k) c)
  simpa using this

theorem adjoin_sub_alg {K : Type*} [Field K] [Algebra k K] (t : K) (c : k) :
    IntermediateField.adjoin k {t - algebraMap k K c} = IntermediateField.adjoin k {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self k t)
      (IntermediateField.algebraMap_mem _ c)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := add_mem (IntermediateField.mem_adjoin_simple_self k (t - algebraMap k K c))
      (IntermediateField.algebraMap_mem (IntermediateField.adjoin k {t - algebraMap k K c}) c)
    simpa using this

theorem exists_zero_sub (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ {t : X.functionField}, Transcendental k t → ∀ a : k,
      ∃ y : CodimOne X, 0 < X.ord (t - algebraMap k X.functionField a) y.1 := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  intro t ht a
  by_contra hno
  push Not at hno
  have hg := transcendental_sub_alg ht a
  have hg0 : t - algebraMap k X.functionField a ≠ 0 := fun h => hg (by rw [h]; exact isAlgebraic_zero)
  apply hg
  have := TrueMembers.isAlgebraic_of_no_poles hX (t - algebraMap k X.functionField a)⁻¹ (fun y => by
    rw [ord_inv hg0]; have := hno y; omega)
  simpa using this.inv

/-- A linear pencil has infinitely many members over `k`-rational places. -/
theorem kRationalMembers_infinite (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsLinearPencil F →
      {D ∈ algTPencil F | ∃ y ∈ D, IsKRational F y}.Infinite := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  intro F _ ⟨t, ht, hF⟩
  subst hF
  have hc := Plin.constOrd_functionFieldAlgebra f
  haveI : Infinite k := by
    haveI := hX.charZero
    exact Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  choose y hy using fun c : k => exists_zero_sub hX ht c
  let S : k → Set (CodimOne X) := fun c =>
    {y' | IsVertical (IntermediateField.adjoin k {t}) y' ∧ pencilRing (IntermediateField.adjoin k {t}) y'.1 = pencilRing (IntermediateField.adjoin k {t}) (y c).1 ∧
      connectedComponentIn (pencilFibre (IntermediateField.adjoin k {t}) (y c) \ pencilBase (IntermediateField.adjoin k {t})) y'.1 =
        connectedComponentIn (pencilFibre (IntermediateField.adjoin k {t}) (y c) \ pencilBase (IntermediateField.adjoin k {t})) (y c).1}
  have hv : ∀ c, IsVertical (IntermediateField.adjoin k {t}) (y c) := fun c => by
    rw [← adjoin_sub_alg t c]
    exact Plin.isVertical_of_pos (transcendental_sub_alg ht c) _ (hy c)
  have hkr : ∀ c, IsKRational (IntermediateField.adjoin k {t}) (y c) := fun c => by
    rw [← adjoin_sub_alg t c]
    exact Plin.isKRational_of_pos hc (transcendental_sub_alg ht c) _ (hy c)
  have hyS : ∀ c, y c ∈ S c := fun c => ⟨hv c, rfl, rfl⟩
  refine Set.infinite_of_injective_forall_mem (f := S) ?_ fun c =>
    ⟨⟨y c, hv c, rfl⟩, y c, hyS c, hkr c⟩
  intro c c' hcc
  by_contra hne
  have h1 : y c ∈ S c' := hcc ▸ hyS c
  have hring := h1.2.1
  have hset := Plin.components_eq_of_pos hc (transcendental_sub_alg ht c') (y c') (hy c')
  rw [adjoin_sub_alg] at hset
  have hmem : y c ∈ {y' : CodimOne X | 0 < X.ord (t - algebraMap k X.functionField c') y'.1} := by
    rw [← hset]
    exact ⟨hv c, hring⟩
  have hp1 := hy c
  have hp2 : 0 < X.ord (t - algebraMap k X.functionField c') (y c).1 := hmem
  have hne' : algebraMap k X.functionField (c' - c) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k X.functionField).injective).2 (sub_ne_zero.2 (Ne.symm hne))
  have h0 : X.ord (algebraMap k X.functionField (c' - c)) (y c).1 = 0 :=
    hc _ (sub_ne_zero.2 (Ne.symm hne)) _
  have hm1 : algebraMap k X.functionField (-1) ≠ 0 := by simp
  have hneg : ∀ x : X.functionField, x ≠ 0 → X.ord (-x) (y c).1 = X.ord x (y c).1 := fun x hx => by
    have : -x = algebraMap k X.functionField (-1) * x := by simp
    rw [this, Scheme.ord_mul hm1 hx, hc (-1) (by simp) _]; simp
  have hg2 : t - algebraMap k X.functionField c' ≠ 0 := fun h =>
    (transcendental_sub_alg ht c') (by rw [h]; exact isAlgebraic_zero)
  have hsum : (t - algebraMap k X.functionField c) + -(t - algebraMap k X.functionField c')
      = algebraMap k X.functionField (c' - c) := by simp
  have := Scheme.ord_add_ge (x := (y c).1) (f := t - algebraMap k X.functionField c)
    (g := -(t - algebraMap k X.functionField c')) (by rw [hsum]; exact hne')
  rw [hsum, h0, hneg _ hg2] at this
  have := lt_min hp1 hp2
  omega

end KLOS

end
