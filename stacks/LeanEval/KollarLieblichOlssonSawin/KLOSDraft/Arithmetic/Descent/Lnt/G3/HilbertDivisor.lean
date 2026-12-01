module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.DivisorSection

set_option maxSynthPendingDepth 3

/-!
# Effective divisors `D_x ∈ |x ⊗ H^m|` with Hilbert polynomial independent of `x` (task S1)

Setting: `X` a regular integral proper surface over a field `k`, `H` ample invertible, `x` ranging
over the numerically trivial classes (`numTrivSubgroup f hdim`), represented by invertible `L`.

* `exists_h2_eq_zero`: `h²(L ⊗ H^m) = 0` for `m ≥ m₁`, uniformly in `L`;
* `exists_h0_pos`: `h⁰(L ⊗ H^m) > 0` for `m ≥ m₀` (`χ(L ⊗ H^m) = χ(H^m) > 0`);
* `exists_regularSection`: a regular section `s` of `L ⊗ H^m`, i.e. an effective Cartier divisor
  `D = Z(s)` with `𝒪(D) ≅ L ⊗ H^m` (`X` integral);
* `exists_hilbertPolynomial`: for every such `s` and `n : ℤ`,
  `χ(D, H^n|_D) = P(n)` where `P = p(n) - p(n - m)` depends only on `m`.
  Here `χ(D, E|_D)` is `chiRestrict`, the Zariski Euler characteristic of the pullback of `E` to
  the closed subscheme `D`.
* `exists_effective_divisor_fixed_hilbert`: the combination.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Opposite

universe u

namespace KLOS.Descent.Lnt.G3

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsIntegral X] [IsNoetherian X]

/-- (i) `h²(L ⊗ H^m) = 0` for `m ≥ m₁`, uniformly in the numerically trivial `L`. -/
theorem exists_h2_eq_zero (hreg : IsRegular X) (hdim : topologicalKrullDim X = 2)
    (H : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]
    (hH : Scheme.Modules.IsAmple X H) :
    ∃ m₁ : ℕ, ∀ m ≥ m₁, ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
      Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L inferInstance ∈
        numTrivSubgroup f hdim →
      HI.hh f (L.tensorObj (HodgeRR.tpow H m)) 2 = 0 :=
  h2_eq_zero_aux f hreg hdim H hH

/-- (ii) `h⁰(L ⊗ H^m) > 0` for `m ≥ m₀`, uniformly in the numerically trivial `L`. -/
theorem exists_h0_pos (hreg : IsRegular X) (hdim : topologicalKrullDim X = 2)
    (H : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]
    (hH : Scheme.Modules.IsAmple X H) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
      Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L inferInstance ∈
        numTrivSubgroup f hdim →
      0 < HI.hh f (L.tensorObj (HodgeRR.tpow H m)) 0 :=
  h0_pos_aux f hreg hdim H hH

/-- (iii) a regular section of `L ⊗ H^m` (hence an effective Cartier divisor in
`|L ⊗ H^m|`, `X` integral). -/
theorem exists_regularSection (hreg : IsRegular X) (hdim : topologicalKrullDim X = 2)
    (H : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]
    (hH : Scheme.Modules.IsAmple X H) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
      Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L inferInstance ∈
        numTrivSubgroup f hdim →
      ∃ s : (L.tensorObj (HodgeRR.tpow H m)).sections,
        IsRegularSection X.sheaf.obj X.ringCatSheaf.property s := by
  obtain ⟨m₀, hm₀⟩ := exists_h0_pos f hreg hdim H hH
  refine ⟨m₀, fun m hm L _ hL => ?_⟩
  obtain ⟨s, hs⟩ := exists_ne_zero_section_of_hh_pos f _ (hm₀ m hm L hL)
  exact exists_regularSection_of_ne_zero _ s hs

/-- (iv) the Hilbert polynomial of `D = Z(s)`, `s ∈ H⁰(L ⊗ H^m)`, depends only on `m`:
`χ(D, H^n|_D) = P(n)` with `P(n) = χ(H^n) - χ(H^{n-m})`. -/
theorem exists_hilbertPolynomial (hreg : IsRegular X) (hdim : topologicalKrullDim X = 2)
    (H : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H] (m : ℕ) :
    ∃ P : Polynomial ℚ, ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
      Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L inferInstance ∈
        numTrivSubgroup f hdim →
      ∀ s : (L.tensorObj (HodgeRR.tpow H m)).sections,
        IsRegularSection X.sheaf.obj X.ringCatSheaf.property s →
      ∀ n : ℤ, (chiRestrict (k := k) f
          (zeroScheme X (L.tensorObj (HodgeRR.tpow H m)) (s.eval (op ⊤))) (HodgeRR.tpow H n) : ℚ)
        = P.eval (n : ℚ) :=
  hilbertPolynomial_aux f hreg hdim H m

/-- **S1.** For `m ≫ 0` there is a polynomial `P` such that every numerically trivial `L` has a
regular section `s` of `L ⊗ H^m`, and for every regular section the zero scheme `D` satisfies
`χ(D, H^n|_D) = P(n)` for all `n`. -/
theorem exists_effective_divisor_fixed_hilbert (hreg : IsRegular X)
    (hdim : topologicalKrullDim X = 2) (H : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]
    (hH : Scheme.Modules.IsAmple X H) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ P : Polynomial ℚ,
      ∀ (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
        Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L inferInstance ∈
          numTrivSubgroup f hdim →
        ∃ s : (L.tensorObj (HodgeRR.tpow H m)).sections,
          IsRegularSection X.sheaf.obj X.ringCatSheaf.property s ∧
          ∀ n : ℤ, (chiRestrict (k := k) f
            (zeroScheme X (L.tensorObj (HodgeRR.tpow H m)) (s.eval (op ⊤)))
              (HodgeRR.tpow H n) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨m₀, hm₀⟩ := exists_regularSection f hreg hdim H hH
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨P, hP⟩ := exists_hilbertPolynomial f hreg hdim H m
  refine ⟨P, fun L _ hL => ?_⟩
  obtain ⟨s, hs⟩ := hm₀ m hm L hL
  exact ⟨s, hs, hP L hL s hs⟩

end KLOS.Descent.Lnt.G3

end
