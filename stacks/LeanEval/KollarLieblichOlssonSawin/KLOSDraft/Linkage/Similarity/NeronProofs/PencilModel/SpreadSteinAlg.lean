module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinAlgPrim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinAlgFibre
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Discriminant
public import Mathlib.FieldTheory.RatFunc.Basic

set_option maxSynthPendingDepth 3

/-!
# Commutative algebra behind `exists_stein_data`

`A = K[t]`, `B` a domain which is a finite `A`-algebra, with `A ↪ B` not surjective (`B` is the ring
of global sections of the Stein factorisation of `Γ ⟶ 𝔸¹_K`).  We produce `θ ∈ B` and its monic
minimal polynomial `g ∈ A[Y]` (a primitive element of `Frac B / K(t)`), and a finite set `F` of
irreducible polynomials such that for `P ∉ F` with a root of `g` modulo `P`, the fibre ring
`B / P B` has a nontrivial idempotent (i.e. its spectrum is disconnected).
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Lsim

/-- **Stein data, algebraic part.** -/
theorem exists_stein_alg {K : Type*} [Field K] [CharZero K] {B : Type*} [CommRing B] [IsDomain B]
    [Algebra K[X] B] [Module.Finite K[X] B] (hinj : Function.Injective (algebraMap K[X] B))
    (hns : ¬ Function.Surjective (algebraMap K[X] B)) :
    ∃ (θ : B) (g : K[X][X]), g.Monic ∧ aeval θ g = 0 ∧ 2 ≤ g.natDegree ∧
      Irreducible (g.map (algebraMap K[X] (RatFunc K))) ∧
      ∃ F : Finset K[X], ∀ P : K[X], P.Monic → Irreducible P → P ∉ F → (∃ a : K[X], P ∣ g.eval a) →
        ∃ e : B ⧸ Ideal.map (algebraMap K[X] B) (Ideal.span {P}),
          IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  obtain ⟨θ, g, hg, hθ, hdvd, hdeg, hirr, d, hd0, hcond⟩ := stein_alg_primitive hinj hns
  exact ⟨θ, g, hg, hθ, hdeg, hirr, stein_alg_fibre θ g hg hθ hdvd hdeg hirr d hd0 hcond⟩

end KLOS.Lsim

end
