module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

set_option maxSynthPendingDepth 3

/-!
# A Nullstellensatz over a non-closed field (node `HT-3`, step S5)

If forms `F_j` have no common zero with coordinates in `L̄` on the zero locus `V(J) ⊆ L̄^ι \ {0}`
of an ideal `J`, then `X_i ^ e ∈ (F) + J` for some `e` (all `i`).  Proof: `L[X]` is Jacobson, so
`√I = ⋂ 𝔪 ⊇ I`; every maximal ideal gives an `L̄`-point of `V(I)`, which is `0`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace KLOS.MordellWeil.Height

universe u

theorem X_pow_mem_of_noCommonZero {L : Type u} [Field L] {ι κ : Type} [Finite ι]
    (J : Ideal (MvPolynomial ι L)) (F : κ → MvPolynomial ι L)
    (h : ∀ v : ι → AlgebraicClosure L, v ≠ 0 → (∀ p ∈ J, aeval v p = 0) →
      ∃ j, aeval v (F j) ≠ 0) :
    ∃ e : ℕ, ∀ i, (X i : MvPolynomial ι L) ^ e ∈ Ideal.span (Set.range F) ⊔ J := by
  classical
  have := Fintype.ofFinite ι
  set I : Ideal (MvPolynomial ι L) := Ideal.span (Set.range F) ⊔ J with hI
  have hX : ∀ i, (X i : MvPolynomial ι L) ∈ I.radical := by
    intro i
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Submodule.mem_sInf]
    rintro m ⟨hIm, hm⟩
    haveI := hm
    letI : Field (MvPolynomial ι L ⧸ m) := Ideal.Quotient.field m
    haveI : Algebra.FiniteType L (MvPolynomial ι L ⧸ m) := inferInstance
    haveI : Module.Finite L (MvPolynomial ι L ⧸ m) := by exact finite_of_finite_type_of_isJacobsonRing L (MvPolynomial ι L ⧸ m)
    let φ : MvPolynomial ι L →ₐ[L] AlgebraicClosure L :=
      (IsAlgClosed.lift (M := AlgebraicClosure L) (R := L) (S := MvPolynomial ι L ⧸ m)).comp
        (Ideal.Quotient.mkₐ L m)
    have hker : ∀ p, φ p = 0 → p ∈ m := by
      intro p hp
      have : (Ideal.Quotient.mkₐ L m) p = 0 := by
        apply (IsAlgClosed.lift (M := AlgebraicClosure L) (R := L)
          (S := MvPolynomial ι L ⧸ m)).injective
        simpa [φ] using hp
      simpa [Ideal.Quotient.eq_zero_iff_mem] using this
    have hφ : ∀ p, p ∈ m → φ p = 0 := by
      intro p hp
      simp [φ, (Ideal.Quotient.eq_zero_iff_mem).2 hp]
    have hvφ : ∀ p, aeval (fun i => φ (X i)) p = φ p := by
      intro p
      have h2 := congrArg (fun f => f p) (MvPolynomial.aeval_unique φ)
      simpa [Function.comp_def] using h2.symm
    by_contra hXi
    have hv : (fun i => φ (X i)) ≠ 0 := by
      intro h0
      exact hXi (hker _ (by simpa using congrFun h0 i))
    obtain ⟨j, hj⟩ := h _ hv (fun p hp => by
      rw [hvφ]; exact hφ p (hIm (Submodule.mem_sup_right hp)))
    rw [hvφ] at hj
    exact hj (hφ _ (hIm (Submodule.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩))))
  choose n hn using fun i => Ideal.mem_radical_iff.1 (hX i)
  refine ⟨Finset.univ.sup n, fun i => ?_⟩
  have : (X i : MvPolynomial ι L) ^ (Finset.univ.sup n) =
      X i ^ n i * X i ^ (Finset.univ.sup n - n i) := by
    rw [← pow_add]; congr 1; have := Finset.le_sup (f := n) (Finset.mem_univ i); omega
  rw [this]
  exact I.mul_mem_right _ (hn i)

end KLOS.MordellWeil.Height

end
