module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.PerfectClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedCoreDescentPerf
public import StacksFrontier.RingTheory.GeometricallyReduced.TFAE

set_option maxSynthPendingDepth 3

/-!
# The generic hyperplane ring over `F(X)` is geometrically reduced

With `𝔽 = F(X)` and `M₀ = (𝔽 ⊗_F R)/(∑ Xᵢ ⊗ gᵢ)`: base changing `M₀` to the root field
`Eₙ = F(X^{1/pⁿ})` gives `(Eₙ ⊗_F R)/(∑ (zⁿᵢ)^{pⁿ} ⊗ gᵢ)`, reduced by
`KLOS.isReduced_hyperplane_of_generated`.  Every finitely generated subalgebra of the perfect
closure `P` of `𝔽` in `K̄` lies in some `Eₙ`, so `P ⊗_𝔽 M₀` is reduced, and by Stacks 030V
(`Algebra.isGeometricallyReduced_tfae`) `L ⊗_𝔽 M₀` is reduced for every field `L ⊇ 𝔽`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS

open scoped TensorProduct
open MvPolynomial

variable {F : Type u} [Field F] [IsAlgClosed F] {R : Type u} [CommRing R] [Algebra F R]
  [Algebra.FiniteType F R] [IsReduced R] {ι : Type} [Fintype ι] [DecidableEq ι]
  (g : ι → R) (j : ι) (hj : IsUnit (g j)) (hu : ChartUnramified F g j hj)

local notation "𝔽" => FractionRing (MvPolynomial ι F)
local notation "K̄" => AlgebraicClosure (FractionRing (MvPolynomial ι F))
local notation "M₀" => (𝔽 ⊗[F] R) ⧸ Ideal.span
  {∑ i, algebraMap (MvPolynomial ι F) 𝔽 (X i) ⊗ₜ[F] g i}

include hu in
theorem isReduced_rootField_tensor (n : ℕ) :
    IsReduced (rootField (F := F) (ι := ι) (ringExpChar F) n ⊗[𝔽] M₀) := by
  set p := ringExpChar F
  set E := rootField (F := F) (ι := ι) p n
  rw [isReduced_hyperplane_baseChange_iff]
  have hmem : ∀ i, rootX (F := F) p n i ∈ E := fun i =>
    ⟨algebraMap (MvPolynomial ι F) 𝔽 (X i), (rootX_pow p n i).symm⟩
  set zE : ι → E := fun i => ⟨rootX p n i, hmem i⟩
  have hx : (∑ i, algebraMap 𝔽 E (algebraMap (MvPolynomial ι F) 𝔽 (X i)) ⊗ₜ[F] g i) =
      ∑ i, (zE i ^ p ^ n) ⊗ₜ[F] g i :=
    Finset.sum_congr rfl fun i _ => by
      congr 1
      exact Subtype.ext (rootX_pow p n i).symm
  let f : E →ₐ[F] K̄ := E.val.restrictScalars F
  have hfz : f ∘ zE = rootX p n := rfl
  have hz : AlgebraicIndependent F zE :=
    AlgebraicIndependent.of_comp f (hfz ▸ algebraicIndependent_rootX p n)
  have hgen : ∀ w : E, ∃ a b : MvPolynomial ι F, b ≠ 0 ∧ w * aeval zE b = aeval zE a := by
    intro w
    obtain ⟨a, b, hb, h⟩ := exists_eq_div_rootX p w.2
    refine ⟨a, b, hb, f.injective ?_⟩
    show f (w * aeval zE b) = f (aeval zE a)
    rw [map_mul, MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    exact h
  have := isReduced_hyperplane_of_generated g j hj hu (p ^ n) ⟨n, rfl⟩ zE hz hgen
  rw [hx]
  exact this

include hu in
theorem isReduced_perfectClosure_tensor :
    IsReduced (perfectClosure 𝔽 K̄ ⊗[𝔽] M₀) := by
  set p := ringExpChar F
  have : ExpChar 𝔽 p := expChar_of_injective_algebraMap (algebraMap F 𝔽).injective p
  set P := perfectClosure 𝔽 K̄
  suffices h : IsReduced (M₀ ⊗[𝔽] P) from
    isReduced_of_injective _ (Algebra.TensorProduct.comm 𝔽 P M₀).injective
  have : Module.Free 𝔽 M₀ := Module.Free.of_divisionRing 𝔽 M₀
  have : Module.Flat 𝔽 M₀ := Module.Flat.of_free
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B ⟨s, hs⟩ => ?_
  have hpow : ∀ w : P, ∃ n : ℕ, (w : K̄) ^ p ^ n ∈ (algebraMap 𝔽 K̄).range := fun w =>
    (mem_perfectClosure_iff_pow_mem p).1 w.2
  choose N hN using hpow
  set n := s.sup N
  have hs' : ∀ w ∈ s, (w : K̄) ∈ rootField (F := F) (ι := ι) p n := by
    intro w hw
    obtain ⟨y, hy⟩ := hN w
    refine ⟨y ^ p ^ (n - N w), ?_⟩
    rw [map_pow, hy, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (Finset.le_sup hw)]
  have hB : B ≤ (rootField (F := F) (ι := ι) p n).toSubalgebra.comap (P.val : P →ₐ[𝔽] K̄) := by
    rw [← hs]
    exact Algebra.adjoin_le fun w hw => hs' w hw
  let f : B →ₐ[𝔽] rootField (F := F) (ι := ι) p n :=
    ((P.val : P →ₐ[𝔽] K̄).comp B.val).codRestrict _ fun b => hB b.2
  have hf : Function.Injective f :=
    (AlgHom.injective_codRestrict _ _ _).2 (P.val.injective.comp Subtype.val_injective)
  have := isReduced_rootField_tensor g j hj hu n
  have : IsReduced (M₀ ⊗[𝔽] rootField (F := F) (ι := ι) p n) :=
    isReduced_of_injective _ (Algebra.TensorProduct.comm 𝔽 _ _).injective
  exact isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id 𝔽 M₀) f)
    (Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf)

include hu in
/-- `M₀` is geometrically reduced over `𝔽 = F(X)`, in the form of Stacks 030S. -/
theorem isReduced_tensor_generic_hyperplane (L : Type u) [Field L] [Algebra 𝔽 L] :
    IsReduced (L ⊗[𝔽] M₀) := by
  set p := ringExpChar F
  have : ExpChar 𝔽 p := expChar_of_injective_algebraMap (algebraMap F 𝔽).injective p
  have : ExpChar K̄ p := expChar_of_injective_algebraMap (algebraMap 𝔽 K̄).injective p
  have : ExpChar (perfectClosure 𝔽 K̄) p :=
    expChar_of_injective_algebraMap (algebraMap 𝔽 (perfectClosure 𝔽 K̄)).injective p
  have := isReduced_perfectClosure_tensor g j hj hu
  have h := ((Algebra.isGeometricallyReduced_tfae 𝔽 p M₀ (perfectClosure 𝔽 K̄) K̄).out 3 5).mp this
  exact h L

end KLOS

end
