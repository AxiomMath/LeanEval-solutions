module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.PairPerturb

set_option maxSynthPendingDepth 3

/-!
# Field-theoretic helpers for the Jouanolou pencil argument
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.Jouanolou.GField

open MvPolynomial

/-- A transcendental `τ ∈ F` gives a `k(T)`-algebra structure on `F` with `T ↦ τ`. -/
theorem exists_ratFunc_algebra {k F : Type*} [Field k] [Field F] [Algebra k F] (τ : F)
    (hτ : Transcendental k τ) :
    ∃ (_ : Algebra (RatFunc k) F) (_ : IsScalarTower k (RatFunc k) F),
      algebraMap (RatFunc k) F RatFunc.X = τ := by
  let K' := IntermediateField.adjoin k {τ}
  let e := RatFunc.algEquivOfTranscendental τ hτ
  let φ : RatFunc k →+* F := (algebraMap K' F).comp e.toRingEquiv.toRingHom
  letI : Algebra (RatFunc k) F := φ.toAlgebra
  have hφ : ∀ c : k, φ (algebraMap k (RatFunc k) c) = algebraMap k F c := by
    intro c
    show algebraMap K' F (e (algebraMap k (RatFunc k) c)) = _
    rw [e.commutes]
    rfl
  refine ⟨inferInstance, IsScalarTower.of_algebraMap_eq (fun c => (hφ c).symm), ?_⟩
  show algebraMap K' F (e RatFunc.X) = τ
  exact RatFunc.algEquivOfTranscendental_X τ hτ

theorem indep_sub {k F : Type*} [Field k] [Field F] [Algebra k F] {x y : F}
    (hxy : AlgebraicIndependent k ![x, y]) (a b : k) :
    AlgebraicIndependent k ![x - algebraMap k F a, y - algebraMap k F b] := by
  rw [AlgebraicIndependent] at hxy ⊢
  let c : Fin 2 → k := ![a, b]
  let T : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
    aeval (fun i => X i - C (c i))
  let T' : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
    aeval (fun i => X i + C (c i))
  have hTT : T'.comp T = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [T, T']
  have hinj : Function.Injective T := fun p q h => by
    have := congrArg T' h
    have h2 : ∀ r, T' (T r) = r := fun r => by
      have := congrArg (fun g => g r) hTT
      simpa using this
    rwa [h2, h2] at this
  have : (aeval ![x - algebraMap k F a, y - algebraMap k F b] : MvPolynomial (Fin 2) k →ₐ[k] F)
      = (aeval ![x, y]).comp T := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i <;> simp [T, c]
  show Function.Injective (aeval ![x - algebraMap k F a, y - algebraMap k F b] :
    MvPolynomial (Fin 2) k →ₐ[k] F)
  rw [this]
  exact hxy.comp hinj

theorem transcendental_div {k F : Type*} [Field k] [Field F] [Algebra k F] {u v : F}
    (h : AlgebraicIndependent k ![u, v]) : Transcendental k (v / u) := by
  have hswap : AlgebraicIndependent k ![v, u] := by
    have := h.comp (![1, 0] : Fin 2 → Fin 2) (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    convert this using 1
    funext i; fin_cases i <;> simp
  have hu : Transcendental k u := by
    have := h.comp (fun _ : Unit => (0 : Fin 2)) (fun _ _ _ => rfl)
    have h' : AlgebraicIndependent k (fun _ : Unit => u) := by
      simpa [Function.comp_def] using this
    exact algebraicIndependent_unique_type_iff.1 h'
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ isAlgebraic_zero)
  rw [KLOS.Bertini.Red.pair_indep_iff hu] at hswap
  intro halg
  apply hswap
  set S := Algebra.adjoin k {u}
  have h1 : IsAlgebraic S (v / u) := halg.extendScalars (algebraMap k S).injective
  have h2 : IsAlgebraic S u :=
    isAlgebraic_algebraMap (R := S) (A := F) (⟨u, Algebra.subset_adjoin rfl⟩ : S)
  have : v = u * (v / u) := by field_simp
  rw [this]
  exact h2.mul h1

end KLOS.Bertini.Jouanolou.GField

end
