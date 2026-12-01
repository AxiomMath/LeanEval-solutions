module

public import CFSG.Adapters.CatalogueFieldBridges.Orthogonal
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointReindexCovarianceBasic
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedReverse
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Orthogonal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Setup

/-!
# Orthogonal carriers: catalogue, corpus model, AutForm carrier (node `o-bridge`)

* §1 `d.Group ≃* StatedProj (StatedOmega (StatedQuad… K))` for `d = B r q` (`q` odd, `r ≥ 3`),
  `D r q` (`r ≥ 4`), `twistedD r q` (`r ≥ 4`), for any finite field `K` of the right order.
* §2 `StatedProj (StatedOmega (StatedQuad… K)) ≃* matrixProjectiveDerived (coordinateQuad… K)`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open TauCeti CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.Adapters.RankTwoModelTransports CFSG.ClassicalInvolution.Upgrade
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.RankThree.PartTwo.Census.Carrier CFSG.ClassicalModels
open CFSG.ComponentClassification.CatalogueBOrthogonalPointReindexCovariance
open NikolovSegal.Quasisimple.LargeField.AutForm NikolovSegal.Quasisimple.Width.Om
open Matrix CFSG.LieType.Universal.Spin

variable {K L : Type} [Field K] [Field L]

/-- Transport of the corpus model `StatedProj (StatedOmega Q)` along a field isomorphism. -/
@[expose] noncomputable def obr_fieldCongr {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : K ≃+* L) {QK : (ι → K) → K} {QL : (ι → L) → L} (hQ : ∀ v, QL (φ ∘ v) = φ (QK v)) :
    StatedProj (StatedOmega QK) ≃* StatedProj (StatedOmega QL) :=
  statedProjCongr (glCongr φ) (map_statedOmega φ hQ) (glCongr_statedScalars φ)

/-! ### §1 Catalogue carriers -/

theorem obr_fieldOrder_B (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid) :
    ValidLieTypeIndex.fieldOrder ⟨.B r q, hv⟩ = q.p ^ q.exponent := by
  simp [ValidLieTypeIndex.fieldOrder]

theorem obr_fieldOrder_D (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.D r q).Valid) :
    ValidLieTypeIndex.fieldOrder ⟨.D r q, hv⟩ = q.p ^ q.exponent := by
  simp [ValidLieTypeIndex.fieldOrder]

theorem obr_fieldOrder_twistedD (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedD r q).Valid) :
    ValidLieTypeIndex.fieldOrder ⟨.twistedD r q, hv⟩ = q.p ^ q.exponent := by
  simp [ValidLieTypeIndex.fieldOrder]

/-- `B_r(q)`, `q` odd, `r ≥ 3`: the catalogue group is `PΩ_{2r+1}(K)` in the corpus model. -/
@[expose] noncomputable def obr_B_equiv (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid)
    (hp : q.p ≠ 2) (hr : 3 ≤ r) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = q.p ^ q.exponent) :
    ValidLieTypeIndex.Group ⟨.B r q, hv⟩ ≃* StatedProj (StatedOmega (StatedQuadOdd r K)) := by
  classical
  have hK' : Nat.card K = ValidLieTypeIndex.fieldOrder ⟨.B r q, hv⟩ := by
    rw [obr_fieldOrder_B]; exact hK
  letI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.B r q, hv⟩
  exact (SpinB.typeBGroupEquivStatedProj_odd r q hv hp hr).trans
    (obr_fieldCongr (nonempty_ringEquiv_validIndex_fixedField ⟨.B r q, hv⟩ K hK').some.symm
      (fun v => statedQuadOdd_comp _ v))

/-- `D_r(q)`, `r ≥ 4`. -/
@[expose] noncomputable def obr_D_equiv (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.D r q).Valid)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = q.p ^ q.exponent) :
    ValidLieTypeIndex.Group ⟨.D r q, hv⟩ ≃* StatedProj (StatedOmega (StatedQuadPlus r K)) := by
  classical
  have hK' : Nat.card K = ValidLieTypeIndex.fieldOrder ⟨.D r q, hv⟩ := by
    rw [obr_fieldOrder_D]; exact hK
  letI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.D r q, hv⟩
  exact (SpinD.typeDGroupEquivStatedProj_of_valid r q hv).trans
    (obr_fieldCongr (nonempty_ringEquiv_validIndex_fixedField ⟨.D r q, hv⟩ K hK').some.symm
      (fun v => statedQuadPlus_comp _ v))

/-- `²D_r(q)`, `r ≥ 4`: the catalogue group is `PΩ⁻_{2r}(K)` for *some* anisotropic plane
`(b,c)`, and then (by `nonempty_statedOmegaMinus_equiv`) for every one. -/
theorem obr_twistedD_equiv (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedD r q).Valid)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = q.p ^ q.exponent) {b c : K}
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    Nonempty (ValidLieTypeIndex.Group ⟨.twistedD r q, hv⟩ ≃*
      StatedProj (StatedOmega (StatedQuadMinus r K b c))) := by
  classical
  have hK' : Nat.card K = ValidLieTypeIndex.fieldOrder ⟨.twistedD r q, hv⟩ := by
    rw [obr_fieldOrder_twistedD]; exact hK
  letI := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.twistedD r q, hv⟩
  have hr : 4 ≤ r := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  obtain ⟨φ⟩ := nonempty_ringEquiv_validIndex_fixedField ⟨.twistedD r q, hv⟩ K hK'
  obtain ⟨b₀, c₀, hirr₀, ⟨eT⟩⟩ :=
    SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid r q hv
  have e1 := obr_fieldCongr (ι := Fin (r - 1) ⊕ Fin (r - 1) ⊕ Fin 2) φ
    (QK := StatedQuadMinus r K b c) (QL := StatedQuadMinus r _ (φ b) (φ c))
    (fun v => statedQuadMinus_comp (b := b) (c := c) φ rfl rfl v)
  obtain ⟨e2⟩ := CFSG.Blueprint.EvenSource.nonempty_statedOmegaMinus_equiv (n := r) (by omega)
    (irreducible_map φ hirr) hirr₀
  exact ⟨eT.trans (e2.symm.trans e1.symm)⟩

/-! ### §2 Corpus model vs. AutForm carrier -/

/-- `PΩ_{2n+1}(K)`: corpus model ≃ `matrixProjectiveDerived (coordinateQuadOdd n K)`. -/
@[expose] noncomputable def obr_oddAF (n : ℕ) (K : Type) [Field K] :
    StatedProj (StatedOmega (StatedQuadOdd n K)) ≃* matrixProjectiveDerived (coordinateQuadOdd n K) :=
  statedProjectiveReindexEquiv (oddIndexEquiv n) (quadOdd n K) (coe_quadOdd n K)

/-- `PΩ⁺_{2n}(K)`. -/
@[expose] noncomputable def obr_plusAF (n : ℕ) (K : Type) [Field K] :
    StatedProj (StatedOmega (StatedQuadPlus n K)) ≃* matrixProjectiveDerived (coordinateQuadPlus n K) :=
  statedProjectiveReindexEquiv (plusIndexEquiv n) (quadPlus n K) (coe_quadPlus n K)

/-- `PΩ⁻_{2n}(K)`. -/
@[expose] noncomputable def obr_minusAF (n : ℕ) (hn : 1 ≤ n) (K : Type) [Field K] (b c : K) :
    StatedProj (StatedOmega (StatedQuadMinus n K b c)) ≃*
      matrixProjectiveDerived (coordinateQuadMinus n K hn b c) :=
  statedProjectiveReindexEquiv (minusIndexEquiv n hn) (quadMinus n K b c) (coe_quadMinus n K b c)

/-! ### §3 The uniform model of `Width/Om` -/

/-- `StatedProj` of equal subgroups. -/
@[expose] def obr_projCongrEq {ι : Type} [Fintype ι] [DecidableEq ι] {H H' : Subgroup (GL ι K)}
    (h : H = H') : StatedProj H ≃* StatedProj H' := by
  subst h; exact MulEquiv.refl _

/-- Reindexing of `GL`. -/
@[expose] def obr_gl {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) : GL ι₁ K ≃* GL ι₂ K :=
  Units.mapEquiv (Matrix.reindexAlgEquiv K K e).toMulEquiv

theorem obr_gl_val {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (A : GL ι₁ K) :
    ((obr_gl e A : GL ι₂ K) : Matrix ι₂ ι₂ K) = Matrix.reindex e e (A : Matrix ι₁ ι₁ K) := rfl

theorem obr_gl_scalars {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) :
    (StatedScalars ι₁ K).map (obr_gl e).toMonoidHom = StatedScalars ι₂ K := by
  have hsc : ∀ a : Kˣ, obr_gl e (GeneralLinearGroup.scalar ι₁ a) = GeneralLinearGroup.scalar ι₂ a := by
    intro a
    apply Units.ext
    rw [obr_gl_val, GeneralLinearGroup.coe_scalar, GeneralLinearGroup.coe_scalar]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply]
    simp only [e.symm.injective.eq_iff]
  ext B
  simp only [Subgroup.mem_map, StatedScalars, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (hsc a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, hsc a⟩

theorem obr_gl_map {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) {Q₁ : (ι₁ → K) → K} {Q₂ : (ι₂ → K) → K}
    (h : ∀ v, Q₂ v = Q₁ (fun i => v (e i))) :
    (StatedOmega Q₁).map (obr_gl e).toMonoidHom = StatedOmega Q₂ := by
  set φ : GL ι₁ K ≃* GL ι₂ K := obr_gl e with hφdef
  have hmv : ∀ (A : GL ι₁ K) (v : ι₂ → K),
      (fun i => (((φ A : GL ι₂ K) : Matrix ι₂ ι₂ K) *ᵥ v) (e i)) =
        (A : Matrix ι₁ ι₁ K) *ᵥ (fun i => v (e i)) := by
    intro A v
    funext i
    simp only [Matrix.mulVec, dotProduct, hφdef, obr_gl_val, Matrix.reindex_apply,
      Matrix.submatrix_apply]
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
  unfold StatedOmega
  rw [Subgroup.map_commutator, MonoidHom.map_closure]
  congr 2

/-- Reindexing of the corpus model. -/
@[expose] noncomputable def obr_reindexProj {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) {Q₁ : (ι₁ → K) → K} {Q₂ : (ι₂ → K) → K}
    (h : ∀ v, Q₂ v = Q₁ (fun i => v (e i))) :
    StatedProj (StatedOmega Q₁) ≃* StatedProj (StatedOmega Q₂) :=
  CFSG.ComponentClassification.ClassicalModelStatedBridge.statedProjCongr (obr_gl e)
    (obr_gl_map e h) (obr_gl_scalars e)

theorem obr_statedOmega_Qf {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (M₀ : Matrix κ κ K) :
    StatedOmega (Qf M₀ : (OI m κ → K) → K) = OmG m M₀ := by
  unfold StatedOmega OmG
  have h : Subgroup.closure {A : GL (OI m κ) K | ∀ v, Qf M₀
      (Matrix.mulVec (A : Matrix (OI m κ) (OI m κ) K) v) = Qf M₀ v} = OG m M₀ :=
    (OG m M₀).closure_eq
  rw [h]

/-- `Fin n ⊕ Fin n ⊕ κ ≃ (Fin n ⊕ κ) ⊕ Fin n`. -/
@[expose] def obr_eXYZ (n : ℕ) (κ : Type) : (Fin n ⊕ Fin n ⊕ κ) ≃ OI n κ where
  toFun x := match x with
    | .inl i => .inl (.inl i)
    | .inr (.inl i) => .inr i
    | .inr (.inr u) => .inl (.inr u)
  invFun y := match y with
    | .inl (.inl i) => .inl i
    | .inl (.inr u) => .inr (.inr u)
    | .inr i => .inr (.inl i)
  left_inv := by rintro (i | i | u) <;> rfl
  right_inv := by rintro ((i | u) | i) <;> rfl

/-- `Fin (m+1) ⊕ Fin (m+1) ≃ (Fin m ⊕ Fin 2) ⊕ Fin m` (last hyperbolic pair becomes `V₀`). -/
@[expose] def obr_ePlus (m : ℕ) : (Fin (m + 1) ⊕ Fin (m + 1)) ≃ OI m (Fin 2) where
  toFun x := match x with
    | .inl i => Fin.lastCases (.inl (.inr 0)) (fun j => .inl (.inl j)) i
    | .inr i => Fin.lastCases (.inl (.inr 1)) (fun j => .inr j) i
  invFun y := match y with
    | .inl (.inl j) => .inl (Fin.castSucc j)
    | .inl (.inr z) => if z = 0 then .inl (Fin.last m) else .inr (Fin.last m)
    | .inr j => .inr (Fin.castSucc j)
  left_inv := by
    rintro (i | i) <;> induction i using Fin.lastCases <;> simp
  right_inv := by
    rintro ((j | z) | j)
    · simp
    · fin_cases z <;> simp
    · simp

/-- `M₀` of the odd model. -/
@[expose] def obr_M₀odd (K : Type) [Field K] : Matrix Unit Unit K := Matrix.of fun _ _ => 1
/-- `M₀` of the minus model. -/
@[expose] def obr_M₀minus {K : Type} [Field K] (b c : K) : Matrix (Fin 2) (Fin 2) K := !![1, b; 0, c]
/-- `M₀` of the plus model. -/
@[expose] def obr_M₀plus (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]

/-- Corpus model ≃ uniform model, odd. -/
@[expose] noncomputable def obr_oddUnif (n : ℕ) (K : Type) [Field K] :
    StatedProj (StatedOmega (StatedQuadOdd n K)) ≃* StatedProj (OmG n (obr_M₀odd K)) :=
  (obr_reindexProj (obr_eXYZ n Unit) (Q₂ := (Qf (obr_M₀odd K) : (OI n Unit → K) → K)) (by
    intro v
    simp [Qf, StatedQuadOdd, obr_eXYZ, vx, vy, vz, obr_M₀odd, dotProduct, Matrix.mulVec, sq])).trans
    (obr_projCongrEq (obr_statedOmega_Qf _))

/-- Corpus model ≃ uniform model, minus. -/
@[expose] noncomputable def obr_minusUnif (n : ℕ) (K : Type) [Field K] (b c : K) :
    StatedProj (StatedOmega (StatedQuadMinus n K b c)) ≃*
      StatedProj (OmG (n - 1) (obr_M₀minus b c)) :=
  (obr_reindexProj (obr_eXYZ (n - 1) (Fin 2))
    (Q₂ := (Qf (obr_M₀minus b c) : (OI (n - 1) (Fin 2) → K) → K)) (by
    intro v
    simp [Qf, StatedQuadMinus, CFSG.MatrixModel.minusQuadCore, obr_eXYZ, vx, vy, vz,
      obr_M₀minus, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring)).trans (obr_projCongrEq (obr_statedOmega_Qf _))

/-- Corpus model ≃ uniform model, plus (`n = m + 1`). -/
@[expose] noncomputable def obr_plusUnif (m : ℕ) (K : Type) [Field K] :
    StatedProj (StatedOmega (StatedQuadPlus (m + 1) K)) ≃* StatedProj (OmG m (obr_M₀plus K)) :=
  (obr_reindexProj (obr_ePlus m) (Q₂ := (Qf (obr_M₀plus K) : (OI m (Fin 2) → K) → K)) (by
    intro v
    simp only [Qf, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, vx, vy, vz, obr_M₀plus,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_castSucc]
    simp [obr_ePlus])).trans (obr_projCongrEq (obr_statedOmega_Qf _))

/-! ### §4 Transport of the standard automorphism classes -/

section Std

variable {A B : Type} [Group A] [Group B]

/-- Transport of an automorphism along `A ≃* B`. -/
@[expose] def obr_tr (e : A ≃* B) (α : MulAut A) : MulAut B := e.symm.trans (α.trans e)

/-- The pull-back of a set of automorphisms. -/
@[expose] def obr_pull (e : A ≃* B) (S : Set (MulAut B)) : Set (MulAut A) :=
  {γ | obr_tr e γ ∈ S}

theorem obr_std_transport (e : A ≃* B) (S : Set (MulAut B))
    (h : ∀ β : MulAut B, ∃ g : B, ∃ γ ∈ S, β = MulAut.conj g * γ) (α : MulAut A) :
    ∃ g : A, ∃ γ ∈ obr_pull e S, α = MulAut.conj g * γ := by
  obtain ⟨g, γ, hγ, hβ⟩ := h (obr_tr e α)
  refine ⟨e.symm g, obr_tr e.symm γ, ?_, ?_⟩
  · show obr_tr e (obr_tr e.symm γ) ∈ S
    have : obr_tr e (obr_tr e.symm γ) = γ := by ext x; simp [obr_tr]
    rw [this]; exact hγ
  · ext x
    have := congrArg (fun f : MulAut B => e.symm (f (e x))) hβ
    simpa [obr_tr, map_mul] using this

end Std

/-! ### §5 Standard forms on every carrier

For any group `A` with an isomorphism `e` onto the AutForm carrier (e.g. `obr_oddAF`, the catalogue
bridges composed with it, or the uniform model), every automorphism is `conj g * γ` with `γ` in the
pull-back of the standard class. -/

variable {A : Type} [Group A] [Finite K]

theorem obr_oddStd (n : ℕ) (hn : 3 ≤ n) (h2 : (2 : K) ≠ 0)
    (e : A ≃* matrixProjectiveDerived (coordinateQuadOdd n K)) (α : MulAut A) :
    ∃ g : A, ∃ γ ∈ obr_pull e (pOmegaOddStd n K), α = MulAut.conj g * γ :=
  obr_std_transport e _ (fun β => by
    obtain ⟨γ, hγ, g, h⟩ := af_pOmegaOdd_std_form n hn K h2 β
    exact ⟨g, γ, hγ, h⟩) α

theorem obr_plusStd (n : ℕ) (hn : 5 ≤ n)
    (e : A ≃* matrixProjectiveDerived (coordinateQuadPlus n K)) (α : MulAut A) :
    ∃ g : A, ∃ γ ∈ obr_pull e (pOmegaPlusStd n ⟨n - 1, by omega⟩ K), α = MulAut.conj g * γ :=
  obr_std_transport e _ (fun β => by
    obtain ⟨γ, hγ, g, h⟩ := af_pOmegaPlus_std_form n hn K β
    exact ⟨g, γ, hγ, h⟩) α

theorem obr_minusStd (n : ℕ) (hn1 : 1 ≤ n) (hn : 4 ≤ n) (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (e : A ≃* matrixProjectiveDerived (coordinateQuadMinus n K hn1 b c)) (α : MulAut A) :
    ∃ g : A, ∃ γ ∈ obr_pull e (pOmegaMinusStd n hn1 K b c), α = MulAut.conj g * γ :=
  obr_std_transport e _ (fun β => by
    obtain ⟨γ, hγ, g, h⟩ := af_pOmegaMinus_std_form n hn1 hn K b c hirr β
    exact ⟨g, γ, hγ, h⟩) α

end NikolovSegal.Quasisimple.LargeField.O
