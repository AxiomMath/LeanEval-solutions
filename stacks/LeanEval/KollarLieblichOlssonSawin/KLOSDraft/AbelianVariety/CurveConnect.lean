module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveConnectGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveConnectAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveConnectBridge

set_option maxSynthPendingDepth 3

/-!
# C1: two `k`-points of a smooth variety lie on a curve (LNT (b), curve route)

See `blueprint/B-descent-LNTb-curve.md` (node K1 = C1) and `blueprint/B-AV-curveconnect.md`.
Statement: for `k` algebraically closed of characteristic `0`, `R` a smooth `k`-domain and two
`k`-points `w₀, w` of `Spec R`, there are a smooth projective geometrically irreducible curve `C`
over `k`, a nonempty open `U ⊆ C`, a morphism `g : U ⟶ Spec R` over `k` and `k`-points
`c₀, c` of `U` with `g c₀ = w₀`, `g c = w`.  (Take `C` the normalization of the closure of an
irreducible curve through `w₀, w` in a projective closure of `Spec R`.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Descent

universe u

namespace KLOS.AV

variable {k : Type u} [Field k]

/-- **C1, density form** (all that `generic_point_lift` needs): the `k`-points joined to `w₀` by a
curve are Zariski dense (every nonzero `f ∈ R` is nonzero at one of them). -/
theorem exists_dense_curveJoined [IsAlgClosed k] [CharZero k]
    (R : Type u) [CommRing R] [Algebra k R] [IsDomain R] [Algebra.Smooth k R]
    (w₀ : constPts (Over.mk (specStruct k R)) k) (f : R) (hf : f ≠ 0) :
    ∃ w : constPts (Over.mk (specStruct k R)) k, CurveJoined (k := k) R w₀ w ∧ ptEval w f ≠ 0 := by
  obtain ⟨φ, 𝔭, hp, hdim, h0, h1, hf'⟩ :=
    exists_point_on_prime_curve R (ptEvalAlg w₀) f hf
  haveI := hp
  refine ⟨ptOfAlgHom φ, curveJoined_of_prime R 𝔭 hdim w₀ (ptOfAlgHom φ) h0 ?_, ?_⟩
  · rw [ptEval_ptOfAlgHom]; exact h1
  · rw [ptEval_ptOfAlgHom]; exact hf'


end KLOS.AV

end
