module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.SectionsEquiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Factorization
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization

set_option maxSynthPendingDepth 3

/-!
# Sections vanishing along a prime divisor, in terms of the divisor of the section

For the ideal sheaf `W = I(closure P)` of a prime divisor `P`, a section `s` of an invertible
module vanishes on `W.subscheme` iff its zero scheme lies in `W` iff `(div g + E)(P) ≥ 1`
(`g` the rational function corresponding to `s`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs
  Stacks.Chow Stacks.Ample Stacks.SectionsVanishingOnSubscheme Stacks.Chow.SectionZeroScheme

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem mem_ker_restriction_iff (W : X.IdealSheafData) (T : X.Modules) [IsInvertibleModule X T]
    (s : Stacks.Bertini.globalSections k f T) :
    s ∈ LinearMap.ker (restrictionMap k f W T) ↔
      zeroSchemeOfSection X T (show Γ(T, ⊤) from s) ≤ W := by
  have h1 : s ∈ LinearMap.ker (restrictionMap k f W T) ↔
      pullbackGlobalSections W.subschemeι T (show Γ(T, ⊤) from s) = 0 := Iff.rfl
  rw [h1, pullbackGlobalSections_eq_zero_iff_factorsThrough T 1 (show Γ(T, ⊤) from s) W.subschemeι,
    AlgebraicGeometry.factorsThrough_ideal_iff_ideal_le_ker, Scheme.IdealSheafData.ker_subschemeι]

section Weil

variable [IsIntegral X] [IsLocallyNoetherian X] {κ : Type u} [Field κ] [Algebra κ X.functionField]
  {S : KStr X κ} {E : Div X}

theorem zeroScheme_le_vanishing_iff [IsNormal X] (hc : IsConstantField X κ) (Mo : SheafModel S E)
    (g : L κ E) (hg0 : (g : X.functionField) ≠ 0) (P : CodimOne X) :
    Stacks.Divisors.zeroScheme X Mo.M (Mo.e g) ≤
        Scheme.IdealSheafData.vanishingIdeal ⟨closure {P.1}, isClosed_closure⟩ ↔
      1 ≤ (divisorOf (g : X.functionField) + E) P := by
  have hgs : g ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  have hsupp := Mo.support_eq g hgs
  have hD0 : ∀ y, 0 ≤ divisorOf (g : X.functionField) y + E y :=
    ((mem_L κ hc).1 g.2).resolve_left hg0
  rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
  constructor
  · intro h
    have hP : P.1 ∈ (Stacks.Divisors.zeroScheme X Mo.M (Mo.e g)).support := h (subset_closure rfl)
    have hP' : P.1 ∈ (divisorOf (g : X.functionField) + E).supp := by
      rw [← hsupp]; exact hP
    obtain ⟨y, hy, hPy⟩ := Set.mem_iUnion₂.1 hP'
    by_cases hyP : y = P
    · subst hyP
      have h1 := hD0 y
      have h2 : (divisorOf (g : X.functionField) + E) y ≠ 0 := hy
      simp only [Pi.add_apply] at h1 h2 ⊢
      omega
    · exact absurd (specializes_iff_mem_closure.2 hPy)
        (not_specializes_codimOne y.2 P.2 (fun h => hyP (Subtype.ext h)))
  · intro h
    have hP' : P.1 ∈ (divisorOf (g : X.functionField) + E).supp :=
      Set.mem_biUnion (x := P) (by
        show (divisorOf (g : X.functionField) + E) P ≠ 0
        omega) (subset_closure rfl)
    have hP : P.1 ∈ (Stacks.Divisors.zeroScheme X Mo.M (Mo.e g)).support := by
      have : P.1 ∈ ((Stacks.Divisors.zeroScheme X Mo.M (Mo.e g)).support : Set X) := by
        rw [hsupp]; exact hP'
      exact this
    intro x hx
    exact (Stacks.Divisors.zeroScheme X Mo.M (Mo.e g)).support.isClosed.closure_subset_iff.2
      (Set.singleton_subset_iff.2 hP) hx

end Weil

end KLOS.FreshPair

end
