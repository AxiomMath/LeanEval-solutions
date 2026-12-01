module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Regular

set_option maxSynthPendingDepth 3

/-!
# Every `k`-point of `ℙ¹` has a prime divisor above it
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.TrueMembers

theorem eq_zero_of_finsum_nonpos {ι : Type*} (g : ι → ℤ) (hfin : (Function.support g).Finite)
    (hn : ∀ i, g i ≤ 0) (h : ∑ᶠ i, g i = 0) (i : ι) : g i = 0 := by
  rw [finsum_eq_sum _ hfin] at h
  by_cases hi : i ∈ hfin.toFinset
  · exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hn j)).1 h i hi
  · simpa using hi

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem exists_zero (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∀ {t : X.functionField}, Transcendental k t → ∀ a : k,
      ∃ y : CodimOne X, 0 < X.ord (t - algebraMap k X.functionField a) y.1 := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hconst := algebraMap_mem_range_stalk (f := f)
  intro t ht a
  by_contra hno
  push Not at hno
  have hh := ne_alg_of_transcendental ht a
  have hsum := sum_ord_mul_degree_eq_zero hX d hdX L (t - algebraMap k X.functionField a)
  have hfin : (Function.support fun y : CodimOne X =>
      X.ord (t - algebraMap k X.functionField a) y.1 * degree k f d L y).Finite :=
    (finite_support_ord hX hh).subset fun y hy => by
      simp only [Function.mem_support] at hy ⊢
      exact left_ne_zero_of_mul hy
  have hz := eq_zero_of_finsum_nonpos _ hfin
    (fun y => mul_nonpos_of_nonpos_of_nonneg (hno y) (degree_pos hX d hdX L hL y).le) hsum
  apply ht
  refine isAlgebraic_of_no_poles hX t fun y => ?_
  have h0 : X.ord (t - algebraMap k X.functionField a) y.1 = 0 := by
    have := hz y
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (degree_pos hX d hdX L hL y).ne'
  have hnn : Nn (fun g : X.functionField => X.ord g y.1) (t - algebraMap k X.functionField a) :=
    Or.inr h0.ge
  have : Nn (fun g : X.functionField => X.ord g y.1) t := by
    have := hnn.add (isOrd_ord hconst y) (Nn.alg (isOrd_ord hconst y) a)
    simpa using this
  exact this.resolve_left (transcendental_ne_zero ht)

end KLOS.TrueMembers

end
