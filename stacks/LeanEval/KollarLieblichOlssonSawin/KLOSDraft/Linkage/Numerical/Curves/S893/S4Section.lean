module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Homog
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Consequences

set_option maxSynthPendingDepth 3

/-!
# S4: the section `s_q = q(s₀, s₁)` and its zero scheme `Z(s_q) = g⁻¹(V(q))`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

/-- **S4** (book 8.9.3, "let `s'` be the defining equation of `p` and `s := π^* s'`").
Let `P = (s₀, s₁)` be a good pencil, `q ∈ k[T]` irreducible of degree `d`, `B ⊂ C` a set of points
none of which in `U` maps to the closed point `p = V(q)`, and suppose all `g_c : D_c ∩ U ⟶ 𝔸¹`
are completely split over `p` (`IsCompletelySplitAt`).  Then the homogenisation
`s := Σ qᵢ s₀ⁱ s₁^{d-i} ∈ Γ(C, L^{m₁ d})` satisfies:

* `Z(s) = g⁻¹(p) ⊂ U` as closed subschemes (since `s|_U = s₁^d · q(f)` and `s|_{Z(s₁)} = q_d s₀^d`
  is nowhere zero), hence `Z(s)` is disjoint from `B`;
* for every irreducible component `D_c`: `D_c ⊄ Z(s)`; `D_c ∩ Z(s)` (scheme-theoretic
  intersection) is the fibre of `g_c` over `p`, which is reduced (the maximal ideal of `p` generates
  the maximal ideal at each point of the fibre: complete splitting), finite (quasi-finite +
  quasi-compact), and each point `z` has `κ(z) ≅ κ(p) = k[T]/(q)` as `k`-algebras.

Proof ingredients: a homogenisation construction on `Γ(C, M^d)` through
`tensorPowModuleAddIso`; `Z(s) ∩ U = Z(s|_U)` = pullback of `V(q) ⊂ 𝔸¹` along `g`
(`zeroSchemeOfSection` is compatible with restriction to opens and with trivialising sections);
`IsReduced (pullback ...)` from the stalk condition of `IsCompletelySplitAt`. -/
theorem exists_section_of_split [CharZero k] [IsReduced C] [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    (P : Pencil L m₁) (hP : P.Good fC) (q : k[X]) (hq : Irreducible q) (B : Set C)
    (hB : ∀ y : P.U.toScheme, P.U.ι y ∈ B → P.g fC y ≠ AffLine.pt q hq)
    (hsplit : ∀ c : C, coheight c = 0 → IsCompletelySplitAt (P.Yg fC c) (AffLine.pt q hq)) :
    ∃ s : Γ(pw L (m₁ * q.natDegree), ⊤),
      Disjoint ((Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).support : Set C) B ∧
      ∀ c : C, coheight c = 0 →
        ¬ closure {c} ⊆
          ((Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).support : Set C) ∧
        IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt c).subschemeι
          (Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).subschemeι) ∧
        (closure {c} ∩
          (Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).support).Finite ∧
        (∀ z ∈ closure {c} ∩
          (Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).support,
          letI := residueAlgebra fC z
          haveI := Fact.mk hq
          Nonempty (C.residueField z ≃ₐ[k] AdjoinRoot q)) :=
  by
  obtain ⟨s, hs⟩ := exists_zeroIdealChar fC P q hq
  refine ⟨s, ?_, fun c hc => ?_⟩
  · refine Set.disjoint_left.2 fun x hx hxB => ?_
    obtain ⟨y, rfl⟩ : x ∈ Set.range P.U.ι := by
      rw [Scheme.Opens.range_ι]; exact hs.1 hx
    exact hB y hxB ((hs.mem_support_iff hq y).1 hx)
  · have hfin := hP.finite_fibre hcurve c hc (AffLine.pt q hq)
    have hint := hs.inter_eq hq c
    refine ⟨?_, hs.isReduced_pullback hq c (hsplit c hc), ?_, ?_⟩
    · intro hsub
      have hcm : c ∈ closure {c} ∩ _ := ⟨subset_closure rfl, hsub (subset_closure rfl)⟩
      rw [hint] at hcm
      obtain ⟨y, hy, hyc⟩ := hcm
      exact hP.Yι_ne c hc hq y hy hyc
    · rw [hint]; exact hfin.image _
    · intro z hz
      rw [hint] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact residue_iso c hq (hsplit c hc) y hy


end KLOS.S893

end
