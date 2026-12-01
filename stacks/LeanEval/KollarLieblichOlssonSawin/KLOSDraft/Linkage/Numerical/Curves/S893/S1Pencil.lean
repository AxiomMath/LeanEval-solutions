module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.Lemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.Pow

set_option maxSynthPendingDepth 3


/-!
# S1: existence of good pencils (book 8.9.3, first step)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}

/-- **S1** (book 8.9.3, first step). For infinitely many `m₁` there is a good pencil
`(s₀, s₁)` in `Γ(C, L^{m₁})`: the sections have no common zero, `s₁` vanishes on no
irreducible component, and `s₀/s₁` is transcendental over `k` on every component (so that
`π = [s₀ : s₁] : C ⟶ ℙ¹` is finite on each component).

Proof: for `m₁ ≫ 0`, `L^{m₁}` is very ample (`Stacks` ample ⟹ very ample power), embed
`C ⊂ ℙᴺ_k`; since `k` is infinite, a `k`-rational codimension-2 linear subspace missing `C`
and not meeting... exists (each component has dimension 1 ≤ N-2... general linear projection),
i.e. two sections of `H⁰(C, L^{m₁})` without common zero and with non-constant ratio on every
component.  Equivalently choose `s₀, s₁` outside finitely many proper subspaces of
`H⁰(C, L^{m₁})` (a proper subspace of a vector space over an infinite field does not cover it;
`m₁` large guarantees `dim H⁰ ≥ 3` on each component via the Riemann–Roch / Serre vanishing,
or the embedding).  Moreover `m₁` can be taken arbitrarily large. -/
theorem exists_good_pencils [CharZero k] [IsReduced C] [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    (L : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple C L) :
    {m₁ : ℕ | 0 < m₁ ∧ ∃ P : Pencil L m₁, P.Good fC}.Infinite := by
  obtain ⟨n, hn, s0, s1, disj, hgood⟩ := exists_sections_good fC L hcurve hL
  obtain ⟨f, hf⟩ := exists_ratio (pw L n) s0 s1
  have hP := hgood f hf
  have hinj : Function.Injective (fun j : ℕ => n * (j + 1)) := fun a b h => by
    have := Nat.eq_of_mul_eq_mul_left hn h
    omega
  refine Set.infinite_of_injective_forall_mem hinj fun j => ?_
  exact ⟨Nat.mul_pos hn (Nat.succ_pos j), good_pencil_pow L fC _ hP (j + 1) (Nat.succ_pos j)⟩

end KLOS.S893

end
