module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalFinrank.Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalFinrank.Primes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalFinrank.Mu
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalFinrank.Regular
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalFinrank.LengthOne

set_option maxSynthPendingDepth 3

/-!
# Pointwise length: `ℓ(𝒪_{T,w}) = μ` for every point `w` of `T = Z(t) ∩ V`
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
theorem length_stalk_comap_toNat (hred : IsReducedInter a h)
    (w : ((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι).subscheme) :
    (Module.length
      (((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι).subscheme.presheaf.stalk w)
      (((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι).subscheme.presheaf.stalk w)).toNat
      = muLen M t a := by
  obtain ⟨x, hx⟩ : ∃ x, x = LocalFinrank.compι (commonZero M t)
    (Stacks.Chow.integralComponentAt h) w := ⟨_, rfl⟩
  have hrange : x ∈ Set.range (LocalFinrank.compι (commonZero M t)
      (Stacks.Chow.integralComponentAt h)) := ⟨w, hx.symm⟩
  rw [LocalFinrank.range_compι, LocalFinrank.coe_support_commonZero M t a hset,
    Stacks.Chow.coe_support_integralComponentAt] at hrange
  obtain ⟨hxa, hxh⟩ := hrange
  have hsupp : ((commonZero M t).support : Set X) = closure {a} :=
    LocalFinrank.coe_support_commonZero M t a hset
  obtain ⟨q, hq⟩ := LocalFinrank.exists_fromSpecStalk_eq hxa
  obtain ⟨g, τ, -, hVg, hJ, hregseq⟩ :=
    exists_regular_sequence_at hX d hdX M t a ha hset hreg h hh hpr x hxa hxh
  have hxne : x ≠ a := fun e => hpr (closure_minimal (Set.singleton_subset_iff.2 (e ▸ hxh))
    isClosed_closure)
  haveI : q.asIdeal.IsPrime := q.isPrime
  have hrad := LocalFinrank.radical_stalk_eq ha hsupp hxne q hq
  have hne := LocalFinrank.ne_maximalIdeal_of_ne hxne q hq
  have hg : IsSMulRegular (X.presheaf.stalk x ⧸ IdealSheafData.stalk (commonZero M t) x) g := by
    rw [hJ]; exact LocalFinrank.isSMulRegular_quotient_ofList τ g hregseq
  have hmain := length_quotient_sup_span_eq_mul (IdealSheafData.stalk (commonZero M t) x) g
    q.asIdeal hrad hne hg
  have hone := LocalFinrank.length_quotient_prime_sup_eq_one ha hpr hred hxa hxh q hq
  have hmu := LocalFinrank.length_localization_quotient_eq_stalk (commonZero M t) x q
  have hlen := LocalFinrank.length_stalk_compι (commonZero M t) (Stacks.Chow.integralComponentAt h) w
  rw [← hx, hVg] at hlen
  rw [hVg] at hone
  rw [hlen, hmain, hone, mul_one, hmu, hq]
  rfl

end KLOS.CoreProof

end
