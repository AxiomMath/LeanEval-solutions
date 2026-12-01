module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S5Proofs.Main

set_option maxSynthPendingDepth 3

/-!
# S5: degree of a reduced regular section on a component
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}

/-- **S5** (degree of the zero scheme of a section; book 8.9.3 "each component meets it in
`deg_{C_i} L^m` points"). For a proper curve `C` over `k`, an invertible `L`, a section `s` of `L^m`
that does not vanish identically on the component `D_c` (`height c = 1`), vanishes on `D_c` only at
regular points of `C`, and meets `D_c` in a finite reduced scheme, one has
`Σ_{z ∈ D_c ∩ Z(s)} [κ(z):k] = m · deg_L(D_c)`.

Proof: on the proper integral curve `D_c`, `Z(s)|_{D_c}` is an effective Cartier divisor
(`D_c` is regular at its points, `s` a nonzerodivisor) with `𝒪(Z(s)|_{D_c}) ≅ L^m|_{D_c}`, so
`deg = m · deg_L(D_c)` (`invertibleCurveDegree`), and `deg(Z) = dim_k Γ(Z, 𝒪_Z) = Σ [κ(z):k]`
when `Z` is reduced.  See the same argument for integral `X` in
`KLOS.cycleDegree_formula` (`Curves/Formula.lean`), `Curves/CurveSide/*`. -/
theorem ptsDeg_zeroScheme_eq_mul_cycleDegree [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    (L : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] (m : ℕ)
    (s : Γ(pw L m, ⊤)) (c : C) (hc : coheight c = 0)
    (hnot : ¬ closure {c} ⊆ ((Stacks.Chow.zeroSchemeOfSection C (pw L m) s).support : Set C))
    (hreg : ∀ x ∈ closure {c} ∩ ((Stacks.Chow.zeroSchemeOfSection C (pw L m) s).support : Set C),
      IsRegPt x)
    (hred : IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt c).subschemeι
      (Stacks.Chow.zeroSchemeOfSection C (pw L m) s).subschemeι))
    (hfin : (closure {c} ∩ ((Stacks.Chow.zeroSchemeOfSection C (pw L m) s).support : Set C)).Finite) :
    (ptsDeg fC (closure {c} ∩ ((Stacks.Chow.zeroSchemeOfSection C (pw L m) s).support : Set C)) : ℤ)
      = m * cycleDegree k fC L c :=
  ptsDeg_zeroScheme_eq_mul_cycleDegree_main L m s c hc (hcurve c hc) hnot hred

end KLOS.S893

end
