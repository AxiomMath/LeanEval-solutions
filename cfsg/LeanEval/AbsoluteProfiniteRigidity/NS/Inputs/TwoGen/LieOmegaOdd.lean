module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen.OmBdd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.CarrierO
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Stated
public import CFSG.ClassicalGroups.Orthogonal.Simple

/-! # TwoGen: model-level generation of `Ω_{2n+1}(K)`, `K` finite of odd characteristic

The generic engine is `OmBdd.genBy_of_omG_quotient`; here it is transported to the corpus models
along the coordinate change `Fin n ⊕ Fin n ⊕ Unit ≃ (Fin n ⊕ Unit) ⊕ Fin n`. -/

@[expose] public section

namespace NikolovSegal.TwoGen

open CFSG.Open Matrix NikolovSegal.Quasisimple.Width.Om

/-- Reindexing of `StatedOmega`, remembering the matrix formula. -/
theorem statedOmega_reindex' {K : Type} [Field K] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) {Q₁ : (ι₁ → K) → K} {Q₂ : (ι₂ → K) → K}
    (h : ∀ v, Q₂ v = Q₁ (fun i => v (e i))) :
    ∃ φ : StatedOmega Q₁ ≃* StatedOmega Q₂, ∀ A : StatedOmega Q₁,
      (((φ A : StatedOmega Q₂) : GL ι₂ K) : Matrix ι₂ ι₂ K) =
        Matrix.reindex e e (((A : StatedOmega Q₁) : GL ι₁ K) : Matrix ι₁ ι₁ K) := by
  let φ : GL ι₁ K ≃* GL ι₂ K := Units.mapEquiv (Matrix.reindexAlgEquiv K K e).toMulEquiv
  have hφ : ∀ A : GL ι₁ K, ((φ A : GL ι₂ K) : Matrix ι₂ ι₂ K) = Matrix.reindex e e (A : Matrix ι₁ ι₁ K) :=
    fun A => rfl
  have hmv : ∀ (A : GL ι₁ K) (v : ι₂ → K),
      (fun i => (((φ A : GL ι₂ K) : Matrix ι₂ ι₂ K) *ᵥ v) (e i)) = (A : Matrix ι₁ ι₁ K) *ᵥ (fun i => v (e i)) := by
    intro A v
    funext i
    simp only [Matrix.mulVec, dotProduct, hφ, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    simp
  have key : ∀ A : GL ι₁ K, (∀ v, Q₂ (((φ A : GL ι₂ K) : Matrix ι₂ ι₂ K) *ᵥ v) = Q₂ v) ↔
      (∀ v, Q₁ ((A : Matrix ι₁ ι₁ K) *ᵥ v) = Q₁ v) := by
    intro A
    constructor
    · intro hA u
      have := hA (fun i => u (e.symm i))
      rw [h, h, hmv] at this
      simpa using this
    · intro hA v
      rw [h, h, hmv]
      exact hA _
  have hS : φ '' {A : GL ι₁ K | ∀ v, Q₁ (Matrix.mulVec (A : Matrix ι₁ ι₁ K) v) = Q₁ v} =
      {B : GL ι₂ K | ∀ v, Q₂ (Matrix.mulVec (B : Matrix ι₂ ι₂ K) v) = Q₂ v} := by
    ext B
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact (key A).2 hA
    · intro hB
      refine ⟨φ.symm B, ?_, by simp⟩
      apply (key _).1
      simpa using hB
  have hmap : (StatedOmega Q₁).map φ.toMonoidHom = StatedOmega Q₂ := by
    unfold StatedOmega
    rw [Subgroup.map_commutator, MonoidHom.map_closure]
    congr 2
  exact ⟨((StatedOmega Q₁).equivMapOfInjective φ.toMonoidHom φ.injective).trans
    (MulEquiv.subgroupCongr hmap), fun A => rfl⟩

/-- Transport of the generic bounded generation to a corpus model related to `Qf M₀` by a
coordinate change. -/
theorem genBy_statedProj_of_reindex {K : Type} [Field K] [Finite K] {ι₁ : Type} [Fintype ι₁]
    [DecidableEq ι₁] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι₁ ≃ OI m κ)
    {Q₁ : (ι₁ → K) → K} (M₀ : Matrix κ κ K) (h : ∀ v, Qf M₀ v = Q₁ (fun i => v (e i)))
    (hnd : (M₀ + M₀ᵀ).det ≠ 0) (hκ : Nonempty κ) (hm : 3 ≤ m)
    [IsSimpleGroup (StatedProj (StatedOmega Q₁))] :
    GenBy (5 + 2 * Fintype.card κ) (StatedProj (StatedOmega Q₁)) := by
  obtain ⟨φ, hφ⟩ := statedOmega_reindex' e h
  let ψ : ↥(OmG m M₀) ≃* ↥(StatedOmega Q₁) :=
    (MulEquiv.subgroupCongr (statedOmega_Qf M₀).symm).trans φ.symm
  let π : ↥(OmG m M₀) →* StatedProj (StatedOmega Q₁) := (QuotientGroup.mk' _).comp ψ.toMonoidHom
  refine OmBdd.genBy_of_omG_quotient M₀ hnd hκ hm π
    ((QuotientGroup.mk'_surjective _).comp ψ.surjective) ?_
  intro γ hγ
  have h1 : ψ γ ∈ (StatedScalars ι₁ K).subgroupOf (StatedOmega Q₁) :=
    (QuotientGroup.eq_one_iff _).1 hγ
  obtain ⟨c, hc⟩ := (Subgroup.mem_subgroupOf.1 h1)
  have h2 := hφ (ψ γ)
  have h3 : φ (ψ γ) = MulEquiv.subgroupCongr (statedOmega_Qf M₀).symm γ := by
    simp [ψ]
  rw [h3] at h2
  refine ⟨c.1, ?_⟩
  have h4 : (((MulEquiv.subgroupCongr (statedOmega_Qf M₀).symm γ : StatedOmega (Qf M₀)) :
      GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) =
      ((γ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) := rfl
  rw [← h4, h2, ← hc]
  ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.diagonal_apply, Matrix.one_apply]

/-- Model-level core, type `B` (odd characteristic). -/
theorem genBy_statedProj_omegaOdd (K : Type) [Field K] [Finite K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) : GenBy cLie (StatedProj (StatedOmega (StatedQuadOdd n K))) := by
  haveI : IsSimpleGroup (StatedProj (StatedOmega (StatedQuadOdd n K))) :=
    CFSG.ClassicalGroups.Orthogonal.isSimpleGroup_statedProj_statedOmega_quadOdd_of_two_ne_zero h2 hn
  let M₀ : Matrix Unit Unit K := Matrix.of fun _ _ => 1
  have hnd : (M₀ + M₀ᵀ).det ≠ 0 := by
    have : M₀ + M₀ᵀ = Matrix.of fun _ _ => (2 : K) := by ext; simp [M₀]; norm_num
    rw [this, Matrix.det_unique]; simpa using h2
  have := genBy_statedProj_of_reindex (eXYZ n Unit) (Q₁ := StatedQuadOdd n K) M₀ (by
    intro v
    simp [Qf, StatedQuadOdd, eXYZ, vx, vy, vz, M₀, dotProduct, Matrix.mulVec, sq]) hnd ⟨()⟩ hn
  exact this.mono (by simp [cLie])

end NikolovSegal.TwoGen
