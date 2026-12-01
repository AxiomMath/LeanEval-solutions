module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Assemble

set_option maxSynthPendingDepth 3

/-!
# Core of book C-8.9.6 (2) ⇒ (1): intersection numbers computed on `A ∩ D`

`X` integral proper over `k` of dimension `d + 1`, invertible sheaves `M_1, …, M_d` with sections
`t_j` whose common zero locus is the curve `A = closure {a}`, `A` inside the regular locus.  For
prime divisors `D_i` not containing `A` such that `A ∩ D_i` are reduced and `k`-isomorphic,
`(M_1 ⋯ M_d · D_1) = (M_1 ⋯ M_d · D_2)`.

Proof (book 8.9.6): at a regular point `p ∈ A ∩ D_i`, `D_i` is principal (UFD), `t_1, …, t_d` is a
regular sequence on `𝒪_{X,p}` and on `𝒪_{D_i,p}`; by Stacks 0BEU iterated along
`D_i ∩ Z(t_1) ∩ ⋯`, `(M_1⋯M_d · D_i) = dim_k Γ(D_i ∩ Z(t_1, …, t_d))
 = Σ_p length_{𝒪_{X,p}} 𝒪_{X,p}/(g_i, t) · [κ(p):k] = μ · Σ_{p ∈ A ∩ D_i} [κ(p):k]`
with `μ = length (𝒪_{X,η_A}/(t))` independent of `i`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem degreeFam_eq_of_isci (hX : NPVar X k f) (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
    (t : ∀ j, Γ(M j, ⊤)) (a : X) (ha : height a = 1)
    (hset : ⋂ j, zeroSupp (M j) (t j) = closure {a})
    (hreg : ∀ x ∈ closure {a}, IsRegPt x) (D₁ D₂ : CodimOne X)
    (hpr₁ : ¬ closure {a} ⊆ closure {D₁.1}) (hpr₂ : ¬ closure {a} ⊆ closure {D₂.1})
    (hred₁ : IsReducedInter a D₁.1) (hred₂ : IsReducedInter a D₂.1)
    (hiso : KIsoPts f (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1})) :
    degreeFam k f d M D₁ = degreeFam k f d M D₂ := by
  rw [CoreProof.degreeFam_eq_muLen_mul hX d hdX M t a ha hset hreg D₁ hpr₁ hred₁,
    CoreProof.degreeFam_eq_muLen_mul hX d hdX M t a ha hset hreg D₂ hpr₂ hred₂,
    ptsDeg_eq_of_kIsoPts hiso]

end KLOS

end
