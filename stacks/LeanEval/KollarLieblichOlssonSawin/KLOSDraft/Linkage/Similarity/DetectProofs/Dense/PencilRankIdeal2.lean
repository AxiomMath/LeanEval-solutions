module

public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection

set_option maxSynthPendingDepth 3

/-!
# Ideal of a linear combination of two sections

The zero scheme of `a • s + b • t` is contained in the join of the zero schemes of `s` and `t`.
This is a small ideal-level lemma used in the rank computations for pencils of sections in the
dense-pencil part of the similarity-detection argument (`Linkage/Similarity/DetectProofs/Dense`).

## Main results
* `KLOS.Lsim.Dense.Rk.zeroScheme_lin_le` : `Z(a • s + b • t) ≤ Z(s) ⊔ Z(t)` for global functions `a, b`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense.Rk

theorem zeroScheme_lin_le {X : Scheme.{u}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (a b : Γ(X, ⊤)) (s t : Γ(L, ⊤)) :
    Stacks.Chow.zeroSchemeOfSection X L (a • s + b • t) ≤
      Stacks.Chow.zeroSchemeOfSection X L s ⊔ Stacks.Chow.zeroSchemeOfSection X L t := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›
  intro U
  show (Stacks.Divisors.zeroScheme X L (a • s + b • t)).ideal U ≤
    (Stacks.Divisors.zeroScheme X L s).ideal U ⊔ (Stacks.Divisors.zeroScheme X L t).ideal U
  rw [Stacks.Divisors.zeroScheme_ideal, Stacks.Divisors.zeroScheme_ideal,
    Stacks.Divisors.zeroScheme_ideal]
  rw [Ideal.span_le]
  rintro _ ⟨φ, rfl⟩
  have h1 : L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (a • s + b • t) =
      X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op a •
        L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s +
      X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op b •
        L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op t := by
    rw [map_add, Scheme.Modules.map_smul, Scheme.Modules.map_smul]
  rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨φ, rfl⟩)))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨φ, rfl⟩)))

end KLOS.Lsim.Dense.Rk

end
