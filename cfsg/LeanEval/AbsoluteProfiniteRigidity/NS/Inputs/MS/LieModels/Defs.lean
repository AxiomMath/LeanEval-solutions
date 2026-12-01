module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Lie
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.T1.UntwistedRank

/-!
# Linear models of groups of Lie type (input of the bounded-dimension engine)

See `BLUEPRINT-MSLie.md`.
-/

@[expose] public section

namespace NikolovSegal.MS

open TauCeti NikolovSegal.T1

universe u

/-- A linear model of `d.Group` (lifted to `Type u`) of dimension `N` over a field of order
`≤ q ^ e`. -/
def HasLinearModel (N e : ℕ) (d : ValidLieTypeIndex) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K),
    Nonempty (LieC.LinearModel (ULift.{u} d.Group) N K) ∧ Fintype.card K ≤ d.1.fieldOrder ^ e

namespace PadAux

variable {K : Type} [Field K] {N N' : ℕ}

/-- The block embedding `A ↦ diag(A, 1)` as a monoid hom. -/
noncomputable def blockHom (e : Fin N' ≃ Fin N ⊕ Fin (N' - N)) :
    Matrix (Fin N) (Fin N) K →* Matrix (Fin N') (Fin N') K where
  toFun A := (Matrix.fromBlocks A 0 0 1).submatrix e e
  map_one' := by
    rw [Matrix.fromBlocks_one]; ext i j; simp [Matrix.one_apply]
  map_mul' A B := by
    have : (Matrix.fromBlocks (A * B) 0 0 (1 : Matrix (Fin (N' - N)) (Fin (N' - N)) K)) =
        Matrix.fromBlocks A 0 0 1 * Matrix.fromBlocks B 0 0 1 := by
      rw [Matrix.fromBlocks_multiply]; simp
    rw [this]
    exact (Matrix.submatrix_mul_equiv _ _ e e e).symm

lemma blockHom_mulVec (e : Fin N' ≃ Fin N ⊕ Fin (N' - N)) (A : Matrix (Fin N) (Fin N) K)
    (v : Fin N' → K) (i : Fin N') :
    ((blockHom e A).mulVec v) i =
      Sum.elim (fun a => (A.mulVec (fun b => v (e.symm (Sum.inl b)))) a)
        (fun b => v (e.symm (Sum.inr b))) (e i) := by
  have h := congrFun (Matrix.submatrix_mulVec_equiv (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (N' - N)) (Fin (N' - N)) K)) v e e) i
  simp only [blockHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [h]
  simp only [Function.comp]
  rw [Matrix.fromBlocks_mulVec]
  rcases hi : e i with a | b <;> simp [Function.comp_def]

/-- the semilinear map on the padded space -/
noncomputable def psi (e : Fin N' ≃ Fin N ⊕ Fin (N' - N)) (σ : K ≃+* K)
    (ψ : (Fin N → K) ≃+ (Fin N → K)) : (Fin N' → K) ≃+ (Fin N' → K) where
  toFun v i := Sum.elim (fun a => ψ (fun b => v (e.symm (Sum.inl b))) a)
    (fun b => σ (v (e.symm (Sum.inr b)))) (e i)
  invFun v i := Sum.elim (fun a => ψ.symm (fun b => v (e.symm (Sum.inl b))) a)
    (fun b => σ.symm (v (e.symm (Sum.inr b)))) (e i)
  left_inv v := by
    funext i
    rcases hi : e i with a | b
    · have hi' : e.symm (Sum.inl a) = i := by rw [← hi]; simp
      simp [hi, hi']
    · have hi' : e.symm (Sum.inr b) = i := by rw [← hi]; simp
      simp [hi, hi']
  right_inv v := by
    funext i
    rcases hi : e i with a | b
    · have hi' : e.symm (Sum.inl a) = i := by rw [← hi]; simp
      simp [hi, hi']
    · have hi' : e.symm (Sum.inr b) = i := by rw [← hi]; simp
      simp [hi, hi']
  map_add' v w := by
    funext i
    rcases hi : e i with a | b
    · simp only [hi, Sum.elim_inl, Pi.add_apply]
      exact congrFun (map_add ψ (fun b => v (e.symm (Sum.inl b))) (fun b => w (e.symm (Sum.inl b)))) a
    · simp [hi, map_add]

end PadAux

/-- Padding: a linear model of dimension `N` gives one of any dimension `N' ≥ N` (block-diagonal
with an identity block; semilinear maps extended by the field automorphism on the new coordinates). -/
theorem LieC.LinearModel.pad {S : Type u} [Group S] {N N' : ℕ} {K : Type} [Field K] (h : N ≤ N')
    (D : LieC.LinearModel S N K) : Nonempty (LieC.LinearModel S N' K) := by
  classical
  let e : Fin N' ≃ Fin N ⊕ Fin (N' - N) :=
    (finCongr (by omega : N' = N + (N' - N))).trans finSumFinEquiv.symm
  let f : (Matrix (Fin N) (Fin N) K) →* Matrix (Fin N') (Fin N') K := PadAux.blockHom e
  have hf : Function.Injective f := by
    intro A B hAB
    ext a b
    have := congrFun (congrFun hAB (e.symm (Sum.inl a))) (e.symm (Sum.inl b))
    simpa [f, PadAux.blockHom] using this
  refine ⟨⟨(Units.map f).comp D.ρ, ?_, ?_⟩⟩
  · exact (Units.map_injective hf).comp D.inj
  · obtain ⟨Γ, hΓ, H⟩ := D.semilin
    refine ⟨Γ, hΓ, fun α hα => ?_⟩
    obtain ⟨σ, ψ, h1, h2⟩ := H α hα
    refine ⟨σ, PadAux.psi e σ ψ, ?_, ?_⟩
    · intro a v
      funext i
      rcases hi : e i with x | y
      · have := congrFun (h1 a (fun b => v (e.symm (Sum.inl b)))) x
        simp only [PadAux.psi, AddEquiv.coe_mk, Equiv.coe_fn_mk, hi, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply]
        exact this
      · simp [PadAux.psi, hi]
    · intro s v
      funext i
      have key : ∀ t : S, ((((Units.map f).comp D.ρ) t : Matrix (Fin N') (Fin N') K)) =
          PadAux.blockHom e (D.ρ t : Matrix (Fin N) (Fin N) K) := fun t => rfl
      rw [key, key, PadAux.blockHom_mulVec]
      rcases hi : e i with x | y
      · simp [PadAux.psi, hi, PadAux.blockHom_mulVec]
        exact congrFun (h2 s _) x
      · simp [PadAux.psi, hi, PadAux.blockHom_mulVec]

theorem HasLinearModel.mono {N N' e e' : ℕ} {d : ValidLieTypeIndex} (hN : N ≤ N') (he : e ≤ e')
    (h : HasLinearModel.{u} N e d) : HasLinearModel.{u} N' e' d := by
  obtain ⟨K, _, _, ⟨D⟩, hK⟩ := h
  obtain ⟨D'⟩ := LieC.LinearModel.pad hN D
  refine ⟨K, inferInstance, inferInstance, ⟨D'⟩, hK.trans (Nat.pow_le_pow_right ?_ he)⟩
  exact Nat.pos_of_ne_zero fun h0 => by
    have := d.1.fieldOrder_pos
    omega

end NikolovSegal.MS
