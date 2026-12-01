module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Scheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.External

set_option maxSynthPendingDepth 3

/-!
# Degrees of divisors attached to a linear pencil

For `F = k(t)` write `P_t(y) = max 0 (-ord_y t)` (the polar divisor of `t`) and
`e_t = ∑_y P_t(y) deg y`. A reduced divisor `S` with `1_S = ord h + m P_t` has `deg S = m e_t`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.TrueMembers

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- The polar divisor of `t`. -/
def pole (t : X.functionField) (y : CodimOne X) : ℤ := max 0 (- X.ord t y.1)

theorem pole_nonneg (t : X.functionField) (y : CodimOne X) : 0 ≤ pole t y := le_max_left _ _

theorem finite_support_ord (hX : NPVar X k f) {h : X.functionField} (hh : h ≠ 0) :
    (Function.support fun y : CodimOne X => X.ord h y.1).Finite := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact IsPrincipal.finite_support (X := X) (D := fun y => X.ord h y.1) ⟨h, hh, fun _ => rfl⟩

theorem finite_support_pole (hX : NPVar X k f) {t : X.functionField} (ht : t ≠ 0) :
    (Function.support (pole t)).Finite := by
  refine (finite_support_ord hX ht).subset fun y hy => ?_
  simp only [Function.mem_support, pole] at hy ⊢
  intro h0
  apply hy
  rw [h0]; simp

/-- The degree `e_t` of the polar divisor. -/
def poleDeg (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f] (d : ℕ) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (t : X.functionField) : ℤ :=
  ∑ᶠ y : CodimOne X, pole t y * degree k f d L y

theorem setDeg_eq_finsum (w : CodimOne X → ℤ) (S : Set (CodimOne X)) :
    setDeg w S = ∑ᶠ y : CodimOne X, Div.ofSet S y * w y := by
  unfold setDeg
  rw [finsum_mem_def]
  refine finsum_congr fun y => ?_
  by_cases hy : y ∈ S <;> simp [Div.ofSet, hy, Set.indicator_apply]

theorem setDeg_eq_of_indicator (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {t : X.functionField} (ht : t ≠ 0) (S : Set (CodimOne X)) {h : X.functionField} (hh : h ≠ 0)
    (m : ℤ) (hind : ∀ y, Div.ofSet S y = X.ord h y.1 + m * pole t y) :
    setDeg (degree k f d L) S = m * poleDeg k f d L t := by
  rw [setDeg_eq_finsum]
  have h1 : (Function.support fun y : CodimOne X => X.ord h y.1 * degree k f d L y).Finite :=
    (finite_support_ord hX hh).subset fun y hy => by
      simp only [Function.mem_support] at hy ⊢
      exact left_ne_zero_of_mul hy
  have h2 : (Function.support fun y : CodimOne X => m * (pole t y * degree k f d L y)).Finite :=
    (finite_support_pole hX ht).subset fun y hy => by
      simp only [Function.mem_support] at hy ⊢
      exact left_ne_zero_of_mul (right_ne_zero_of_mul hy)
  have : (fun y => Div.ofSet S y * degree k f d L y) =
      fun y => X.ord h y.1 * degree k f d L y + m * (pole t y * degree k f d L y) := by
    funext y; rw [hind y]; ring
  rw [this, finsum_add_distrib h1 h2, sum_ord_mul_degree_eq_zero hX d hdX L h, zero_add]
  exact (mul_finsum (fun y => pole t y * degree k f d L y) m).symm

theorem finsum_div_add_pole_eq (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {t : X.functionField} (ht : t ≠ 0) {h : X.functionField} (hh : h ≠ 0)
    (Z : CodimOne X → ℤ) (hZ : ∀ y, Z y = X.ord h y.1 + pole t y) :
    ∑ᶠ y : CodimOne X, Z y * degree k f d L y = poleDeg k f d L t := by
  have h1 : (Function.support fun y : CodimOne X => X.ord h y.1 * degree k f d L y).Finite :=
    (finite_support_ord hX hh).subset fun y hy => by
      simp only [Function.mem_support] at hy ⊢
      exact left_ne_zero_of_mul hy
  have h2 : (Function.support fun y : CodimOne X => pole t y * degree k f d L y).Finite :=
    (finite_support_pole hX ht).subset fun y hy => by
      simp only [Function.mem_support] at hy ⊢
      exact left_ne_zero_of_mul hy
  have : (fun y => Z y * degree k f d L y) =
      fun y => X.ord h y.1 * degree k f d L y + pole t y * degree k f d L y := by
    funext y; rw [hZ y]; ring
  rw [this, finsum_add_distrib h1 h2, sum_ord_mul_degree_eq_zero hX d hdX L h, zero_add]
  rfl

theorem finite_support_div_add_pole (hX : NPVar X k f) {t : X.functionField} (ht : t ≠ 0)
    {h : X.functionField} (hh : h ≠ 0) (Z : CodimOne X → ℤ)
    (hZ : ∀ y, Z y = X.ord h y.1 + pole t y) : (Function.support Z).Finite :=
  ((finite_support_ord hX hh).union (finite_support_pole hX ht)).subset fun y hy => by
    simp only [Function.mem_support] at hy
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hy (by rw [hZ y, hc.1, hc.2]; rfl)

end KLOS.TrueMembers

end
