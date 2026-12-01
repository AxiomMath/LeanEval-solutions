module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.GeometricInj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.SpreadL3

set_option maxSynthPendingDepth 3

/-! # Specialisation, step L3 (assembly wrapper) -/

@[expose] public noncomputable section

universe u v w

namespace KLOS.Conic

/-- (L3) Assembly: `F = k(s)` of transcendence degree one, `x' : s → k'(X)` satisfying all
relations of `s` with a nonconstant value at a transcendental generator gives `F → k'(X)`. -/
theorem exists_embedding_of_relations {k : Type u} [Field k] {F : Type v} [Field F] [Algebra k F]
    (h1 : Algebra.trdeg k F = 1) (s : Finset F) (hs : IntermediateField.adjoin k (s : Set F) = ⊤)
    {K : Type u} [Field K] [Algebra k K] (x' : s → RatFunc K)
    (hx' : ∀ g : MvPolynomial s k,
      MvPolynomial.aeval (fun i : s => (i : F)) g = 0 → MvPolynomial.aeval x' g = 0)
    (t : s) (ht : Transcendental k (t : F))
    (hnc : x' t ∉ Set.range (algebraMap K (RatFunc K))) :
    ∃ ι' : F →ₐ[k] RatFunc K, ∀ i : s, ι' i = x' i :=
  SpreadL3.exists_embedding h1 s hs x' hx' t ht hnc

end KLOS.Conic

end
