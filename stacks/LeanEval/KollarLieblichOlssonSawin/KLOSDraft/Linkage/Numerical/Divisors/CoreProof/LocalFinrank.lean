module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.FiniteScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalFinrank.Pointwise

set_option maxSynthPendingDepth 3

/-!
# `dim_k Γ(T, 𝒪_T) = μ · Σ_{z ∈ A ∩ V} [κ(z) : k]` (book 8.9.6)

Uses the associativity formula `length_quotient_sup_span_eq_mul` for `𝒪_{X,x}/(τ) ` against `g`,
the regular sequence `(τ, g)` from `exists_regular_sequence_at`, reducedness of `A ∩ V`
(`length 𝒪_{X,x}/(P_a + (g)) = 1`) and `finrank_globalSections_eq_finsum_length`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.CoreProof

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

variable (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
  (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
  (t : ∀ j, Γ(M j, ⊤)) (a : X) (ha : height a = 1)
  (hset : ⋂ j, zeroSupp (M j) (t j) = closure {a})
  (hreg : ∀ x ∈ closure {a}, IsRegPt x) (h : X) (hh : coheight h = 1)
  (hpr : ¬ closure {a} ⊆ closure {h})

include hX hdX ha hset hreg hh hpr in
theorem finrank_commonZero_comap (hred : IsReducedInter a h) :
    letI := idealSubschemeAlgebra ((Stacks.Chow.integralComponentAt h).subschemeι ≫ f)
      ((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι)
    Module.finrank k Γ(((commonZero M t).comap
      (Stacks.Chow.integralComponentAt h).subschemeι).subscheme, ⊤) =
      muLen M t a * ptsDeg f (closure {a} ∩ closure {h}) := by
  set V := Stacks.Chow.integralComponentAt h with hV
  set T := (commonZero M t).comap V.subschemeι with hT
  haveI : IsProper (V.subschemeι ≫ f) := inferInstance
  haveI : IsProper (T.subschemeι ≫ V.subschemeι ≫ f) := inferInstance
  haveI : IsFinite (T.subschemeι ≫ V.subschemeι ≫ f) :=
    isFinite_of_isProper_of_dim_le_zero _
      (commonZero_comap_dim_le_zero d M t a ha hset h hh hpr)
  have h1 := finrank_globalSections_eq_finsum_length (T.subschemeι ≫ V.subschemeι ≫ f)
  have h2 : ∀ w : T.subscheme,
      (Module.length (T.subscheme.presheaf.stalk w) (T.subscheme.presheaf.stalk w)).toNat *
        (letI := residueAlgebra (T.subschemeι ≫ V.subschemeι ≫ f) w;
          Module.finrank k (T.subscheme.residueField w)) =
      muLen M t a *
        (letI := residueAlgebra (T.subschemeι ≫ V.subschemeι ≫ f) w;
          Module.finrank k (T.subscheme.residueField w)) := fun w => by
    rw [length_stalk_comap_toNat hX d hdX M t a ha hset hreg h hh hpr hred w]
  have h3 := finsum_finrank_residueField_eq_ptsDeg_range (LocalFinrank.compι
    (commonZero M t) V) f
  rw [LocalFinrank.range_compι, LocalFinrank.coe_support_commonZero M t a hset, hV,
    Stacks.Chow.coe_support_integralComponentAt] at h3
  refine h1.trans ?_
  rw [finsum_congr h2, ← h3]
  exact (mul_finsum _ _).symm

end KLOS.CoreProof

end
