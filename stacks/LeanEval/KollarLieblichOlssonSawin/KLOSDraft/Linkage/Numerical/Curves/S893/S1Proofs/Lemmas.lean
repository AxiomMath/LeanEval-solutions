module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.Core
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic

set_option maxSynthPendingDepth 3

/-!
# S1: decomposition of `exists_good_pencils`

`exists_good_pencils` follows from three facts (the main theorem is assembled in `S1Pencil.lean`):

* `exists_ratio`: the ratio `f = s₀/s₁` exists on `U = C ∖ Z(s₁)` (a section of an invertible
  module is a basis on its nonvanishing locus);
* `exists_sections_good`: for one `n > 0` there are sections `s₀, s₁ ∈ Γ(C, L^n)` without common
  zero such that the (unique) ratio is `Good`;
* `good_pencil_pow` (in `Pow.lean`, proved): a good pencil of degree `n` gives a good pencil of degree `n * j`
  (`(s₀^j, s₁^j)` with ratio `f^j`; `g_j = g ∘ (T ↦ T^j)` is dominant as a composite of dominant
  maps), so the degrees `n, 2n, 3n, …` give infinitely many `m₁`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] (fC : C ⟶ Spec (.of k))
  (L : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]

/-- (S1a) On `U = C ∖ Z(s₁)` the section `s₁` of an invertible module is a basis, so
`s₀|_U = f • s₁|_U` for some `f ∈ Γ(C, U)`.  Proof: `Stacks.SheafOfModules.isIso_over_nonvanishingOpen`
(Tag 01CY) / `bijective_smul_eval_of_le_nonvanishingOpen`, bridged to `Stacks.Ample.nonvanishingLocus`
(`Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit`), or by gluing local ratios. -/
theorem exists_ratio (M : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 M]
    (s0 s1 : Γ(M, ⊤)) :
    ∃ f : Γ(C, nvOpen M s1), resU (nvOpen M s1) s0 = f • resU (nvOpen M s1) s1 := by
  have hV : nvOpen M s1 ≤ Stacks.SheafOfModules.nonvanishingOpen (X := C.toRingedSpace) M
      (Stacks.SheafOfModules.sectionsOfTop M s1) := by
    intro x hx
    have := Stacks.AmpleBridge.nonvanishingLocus_sectionsOfTop M s1
    have hx' : x ∈ Stacks.Ample.nonvanishingLocus M s1 := hx
    rw [← this] at hx'
    exact hx'
  have hb := Stacks.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen (X := C.toRingedSpace) M
    (Stacks.SheafOfModules.sectionsOfTop M s1) _ hV
  obtain ⟨f, hf⟩ := hb.2 ((Stacks.SheafOfModules.sectionsOfTop M s0).eval (Opposite.op (nvOpen M s1)))
  exact ⟨f, hf.symm⟩

/-- (S1c, the core; EXTERNAL-ish: ample ⟹ very ample power, general linear projection) For some
`n > 0` there are sections `s₀, s₁` of `L^n` without common zero such that, for the (unique)
ratio `f`, the pencil is good.  Math: `L^n` very ample for `n ≫ 0`; `k` infinite so a general
pair of sections (outside finitely many proper subspaces of `H⁰(C, L^n)`, using `dim H⁰ ≥ 3` on
every component) has no common zero, `s₁` is nonzero at every generic point, and `s₀/s₁` is not
algebraic over `k` in `k(D_c)` for every component `D_c`. -/
theorem exists_sections_good [CharZero k] [IsReduced C] [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    (hL : Scheme.Modules.IsAmple C L) :
    ∃ n : ℕ, 0 < n ∧ ∃ (s0 s1 : Γ(pw L n, ⊤))
      (disj : Disjoint ((Stacks.Chow.zeroSchemeOfSection C (pw L n) s0).support : Set C)
        ((Stacks.Chow.zeroSchemeOfSection C (pw L n) s1).support : Set C)),
      ∀ (f : Γ(C, nvOpen (pw L n) s1))
        (hf : resU (nvOpen (pw L n) s1) s0 = f • resU (nvOpen (pw L n) s1) s1),
        (Pencil.mk s0 s1 disj f hf).Good fC :=
  exists_sections_good_core fC L hcurve hL

end KLOS.S893

end
