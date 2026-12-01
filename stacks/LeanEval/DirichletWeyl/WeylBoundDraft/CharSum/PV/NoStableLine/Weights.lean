module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.InvariantLine
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Rep
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# NS-b (V3b, weights): purity transfers to the two constituents

If `charpoly σ(g) = (X − κ_K g)(X − κ_Q g)` and all Frobenius eigenvalues of `σ` have absolute
value `p^{deg y/2}`, then `|ι' κ_K(F_y^k)| = |ι' κ_Q(F_y^k)| = p^{k·deg y/2}`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Polynomial

namespace DirichletWeylBound.CharSum.NoStableLine

variable {p : ℕ} [Fact p.Prime] {U : Scheme.{0}} [ConnectedSpace U]
  (f : U ⟶ Spec (.of (ZMod p))) [LocallyOfFiniteType f] (x : GeometricPoint U)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- **(NS-b, sorried leaf)** Weights of the constituents.

Proof sketch.  `σ(F^k) = σ(F)^k`, so the roots of `charpoly σ(F^k)` are the `z^k`, `z` a root of
`charpoly σ(F)` (over `ℂ`; reuse `eval_charpoly_pow` in `FibreSheaf/Rep.lean`, or diagonalise over
`ℂ`).  By `hchar`, `ι' κ_K(F^k)` and `ι' κ_Q(F^k)` are roots of `(charpoly σ(F^k)).map ι`
(apply `ι'` to `hchar`, using `hι'`), hence of the form `z^k` with `‖z‖ = √(p^{deg y})`. -/
theorem weight_of_pure (ι : ℚ_[ℓ] →+* ℂ) (σ : EtaleFundamentalGroup U x →* GL (Fin 2) ℚ_[ℓ])
    (hpure : PureHalf f x ℓ ι σ)
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] (ι' : E →+* ℂ)
    (hι' : ∀ q, ι' (algebraMap ℚ_[ℓ] E q) = ι q)
    (H : Subgroup (EtaleFundamentalGroup U x)) (κK κQ : H →* Eˣ)
    (hchar : ∀ g : H, (((σ (g : EtaleFundamentalGroup U x) : GL (Fin 2) ℚ_[ℓ]) :
          Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly).map (algebraMap ℚ_[ℓ] E) =
        (Polynomial.X - C ((κK g : Eˣ) : E)) * (Polynomial.X - C ((κQ g : Eˣ) : E)))
    (y : closedPoints U) (k : ℕ) (hk : 0 < k) (h : geometricFrobeniusFamily f x y ^ k ∈ H) :
    ‖ι' ((κK ⟨_, h⟩ : Eˣ) : E)‖ = Real.sqrt ((p : ℝ) ^ (residueDegree f y.1 * k)) ∧
    ‖ι' ((κQ ⟨_, h⟩ : Eˣ) : E)‖ = Real.sqrt ((p : ℝ) ^ (residueDegree f y.1 * k)) := by
  classical
  set A : Matrix (Fin 2) (Fin 2) ℚ_[ℓ] :=
    ((σ (geometricFrobeniusFamily f x y) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ])
    with hA
  have hσ : (((σ (geometricFrobeniusFamily f x y ^ k) : GL (Fin 2) ℚ_[ℓ]) :
      Matrix (Fin 2) (Fin 2) ℚ_[ℓ])) = A ^ k := by
    rw [map_pow, Units.val_pow_eq_pow_val]
  have hcomp : ι'.comp (algebraMap ℚ_[ℓ] E) = ι := RingHom.ext hι'
  have hmap : ((A ^ k).charpoly).map ι = ((A.map ι) ^ k).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
    exact map_pow ι.mapMatrix A k
  have hsq : Real.sqrt ((p : ℝ) ^ (residueDegree f y.1 * k)) =
      Real.sqrt ((p : ℝ) ^ residueDegree f y.1) ^ k := by
    have h0 : 0 ≤ (p : ℝ) ^ residueDegree f y.1 := by positivity
    have h1 : (p : ℝ) ^ (residueDegree f y.1 * k) =
        (Real.sqrt ((p : ℝ) ^ residueDegree f y.1) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul (Real.sqrt _) 2 k, Real.sq_sqrt h0, pow_mul]
    rw [h1, Real.sqrt_sq (by positivity)]
  have key : ∀ c : ℂ, (((A.map ι) ^ k).charpoly).eval c = 0 →
      ‖c‖ = Real.sqrt ((p : ℝ) ^ (residueDegree f y.1 * k)) := by
    intro c hc
    rw [eval_charpoly_pow _ hk] at hc
    have hmul := (mul_eq_zero.mp hc).resolve_left (by simp)
    obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hmul)
    have hrk : r ^ k = c := by
      have := (Polynomial.mem_roots (Polynomial.monic_X_pow_sub_C c hk.ne').ne_zero).mp hr
      simpa [sub_eq_zero] using this
    have hroot : ((A.charpoly).map ι).IsRoot r := by
      rw [← Matrix.charpoly_map]; exact hr0
    rw [hsq, ← hrk, norm_pow, hpure y r hroot]
  have hg := congrArg (Polynomial.map ι') (hchar ⟨_, h⟩)
  rw [Polynomial.map_map, hcomp, Polynomial.map_mul] at hg
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hg
  have hg' : ((A ^ k).charpoly).map ι = (Polynomial.X - C (ι' ((κK ⟨_, h⟩ : Eˣ) : E))) *
      (Polynomial.X - C (ι' ((κQ ⟨_, h⟩ : Eˣ) : E))) := by
    simpa [hσ] using hg
  rw [hmap] at hg'
  constructor
  · apply key
    have := congrArg (Polynomial.eval (ι' ((κK ⟨_, h⟩ : Eˣ) : E))) hg'
    simpa using this
  · apply key
    have := congrArg (Polynomial.eval (ι' ((κQ ⟨_, h⟩ : Eˣ) : E))) hg'
    simpa using this

end DirichletWeylBound.CharSum.NoStableLine
