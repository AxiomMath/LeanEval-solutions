module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Bridge

set_option maxSynthPendingDepth 3

/-!
# S4 (4a): the homogenisation `s_q = Σ qᵢ s₀ⁱ s₁^{d-i}`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] (fC : C ⟶ Spec (.of k))
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

/-- (4a-ii) The homogenisation `s = Σ qᵢ s₀ⁱ s₁^{d-i} ∈ Γ(C, L^{m₁ d})` and the power `t = s₁^d`:
on `U` we have `s = q(f) • t` with `t` nowhere zero, and `s` is nowhere zero off `U` (there
`s = q_d s₀^d` modulo `s₁`, and `s₀` has no zero on `Z(s₁)`).

Proof sketch (EXTERNAL plumbing): in the graded section ring `Γ_*(C, L)`
(`Stacks.GradedSections.sectionRing L`, with `Stacks.AmpleFiniteAvoidance` vanishing primes
`𝔭_x`) form `s = Σ q_i s₀^i s₁^{d-i}` (degree `m₁ d`); `t = s₁^d`. Nonvanishing: `X_{s₁^d} = X_{s₁}`
by `nonvanishingLocus_mul`; for `x ∉ U` `s ≡ q_d s₀^d` mod the prime `𝔭_x ∋ s₁`, `s₀ ∉ 𝔭_x`.
The identity on `U` is checked on stalks. The modules `natTensorPow L n` and
`Stacks.Ample.tensorPowModule C L n` are equal (`natTensorPow_eq_tensorPow`). -/
theorem exists_section_local (P : Pencil L m₁) (q : k[X]) (hq : Irreducible q) :
    ∃ s t : Γ(pw L (m₁ * q.natDegree), ⊤),
      (P.U : Set C) ⊆ Stacks.Ample.nonvanishingLocus (pw L (m₁ * q.natDegree)) t ∧
      resU P.U s = qf fC P q • resU P.U t ∧
      ∀ x, x ∉ P.U → x ∈ Stacks.Ample.nonvanishingLocus (pw L (m₁ * q.natDegree)) s := by
  obtain ⟨d, hd⟩ : ∃ d, q.natDegree = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Polynomial.natDegree_pos_iff_degree_pos.2
      (Polynomial.degree_pos_of_irreducible hq)).ne'
  rw [hd]
  exact exists_section_local_aux P q d hd

/-- (4a) The homogenisation exists and its zero scheme is `Z(s_q) ∩ U = V(q(f))`,
`Z(s_q) ⊆ U`. -/
theorem exists_zeroIdealChar (P : Pencil L m₁) (q : k[X]) (hq : Irreducible q) :
    ∃ s : Γ(pw L (m₁ * q.natDegree), ⊤), ZeroIdealChar fC P q s := by
  obtain ⟨s, t, h1, h2, h3⟩ := exists_section_local fC P q hq
  exact ⟨s, zeroScheme_of_local s t P.U (qf fC P q) h1 h2 h3⟩

end KLOS.S893

end
