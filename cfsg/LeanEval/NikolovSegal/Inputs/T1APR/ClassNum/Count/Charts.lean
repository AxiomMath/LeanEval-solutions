module

public import LeanEval.NikolovSegal.Inputs.T1APR.ClassNum.Count.Pieces

/-!
# Class numbers: charts of a two-generated invariant subspace
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.ClassNum

open Module

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {σ : F →+* F}

/-- A chart of a `g`-stable subspace `W`: coordinates in which `g` is a matrix. -/
theorem exists_chart [FiniteDimensional F V] (g : V ≃ₗ[F] V) (W : Submodule F V)
    (hW : ∀ x ∈ W, g x ∈ W) :
    ∃ (e : (Fin (finrank F W) → F) →ₗ[F] V) (c : Matrix.GeneralLinearGroup (Fin (finrank F W)) F),
      Function.Injective e ∧ LinearMap.range e = W ∧
        ∀ x, g (e x) = e ((c : Matrix (Fin (finrank F W)) (Fin (finrank F W)) F).mulVec x) := by
  let b := Module.finBasis F W
  let E : (Fin (finrank F W) → F) ≃ₗ[F] W := b.equivFun.symm
  let gW : W →ₗ[F] W := (g : V →ₗ[F] V).restrict hW
  have hinj : Function.Injective gW := fun x y h => Subtype.ext (g.injective (congrArg Subtype.val h))
  let gW' := LinearEquiv.ofInjectiveEndo gW hinj
  let φ : (Fin (finrank F W) → F) ≃ₗ[F] (Fin (finrank F W) → F) := (E.trans gW').trans E.symm
  refine ⟨W.subtype ∘ₗ E.toLinearMap, glOfEquiv φ, ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp E.injective
  · rw [LinearMap.range_comp]
    simp
  · intro x
    rw [mulVec_glOfEquiv]
    simp [φ, gW', gW]

theorem exists_chart_of_isConj (g : V ≃ₗ[F] V) {d : ℕ} (e0 : (Fin d → F) →ₗ[F] V)
    (c0 c : Matrix.GeneralLinearGroup (Fin d) F)
    (hg0 : ∀ x, g (e0 x) = e0 ((c0 : Matrix (Fin d) (Fin d) F).mulVec x)) (h : IsConj c0 c) :
    ∃ e : (Fin d → F) →ₗ[F] V, LinearMap.range e = LinearMap.range e0 ∧
      (Function.Injective e0 → Function.Injective e) ∧
      ∀ x, g (e x) = e ((c : Matrix (Fin d) (Fin d) F).mulVec x) := by
  obtain ⟨a, ha⟩ := isConj_iff.1 h
  have h1 : ∀ x, ((a⁻¹ : Matrix.GeneralLinearGroup (Fin d) F) : Matrix (Fin d) (Fin d) F).mulVec
      ((a : Matrix (Fin d) (Fin d) F).mulVec x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]
    simp
  have h2 : ∀ x, (a : Matrix (Fin d) (Fin d) F).mulVec
      (((a⁻¹ : Matrix.GeneralLinearGroup (Fin d) F) : Matrix (Fin d) (Fin d) F).mulVec x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]
    simp
  refine ⟨e0 ∘ₗ Matrix.mulVecLin ((a⁻¹ : Matrix.GeneralLinearGroup (Fin d) F) :
    Matrix (Fin d) (Fin d) F), ?_, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨(a : Matrix (Fin d) (Fin d) F).mulVec y, by simp [h1]⟩
  · intro hi x y hxy
    have := hi hxy
    simp only [Matrix.mulVecLin_apply] at this
    have := congrArg (fun z => (a : Matrix (Fin d) (Fin d) F).mulVec z) this
    simpa [h2] using this
  · intro x
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [hg0, Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ha]
    simp [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, mul_assoc]

theorem chart_pow (g : V ≃ₗ[F] V) {d : ℕ} (e : (Fin d → F) →ₗ[F] V)
    (c : Matrix (Fin d) (Fin d) F) (hg : ∀ x, g (e x) = e (c.mulVec x)) (n : ℕ) (x : Fin d → F) :
    e ((c ^ n).mulVec x) = (g ^ n) (e x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih, pow_succ]
    show (g ^ n) (e (c.mulVec x)) = (g ^ n) (g (e x))
    rw [hg]

theorem twoGenMat_of_chart (g : V ≃ₗ[F] V) {d : ℕ} (e : (Fin d → F) →ₗ[F] V)
    (he : Function.Injective e) (c : Matrix.GeneralLinearGroup (Fin d) F)
    (hg : ∀ x, g (e x) = e ((c : Matrix (Fin d) (Fin d) F).mulVec x)) (v w : V)
    (hr : LinearMap.range e = twoGen g v w) : TwoGenMat c := by
  have hv : v ∈ LinearMap.range e := by
    rw [hr]; exact Submodule.subset_span (Or.inl ⟨0, by simp⟩)
  have hw : w ∈ LinearMap.range e := by
    rw [hr]; exact Submodule.subset_span (Or.inr ⟨0, by simp⟩)
  obtain ⟨x, rfl⟩ := hv
  obtain ⟨y, rfl⟩ := hw
  refine ⟨x, y, ?_⟩
  apply Submodule.map_injective_of_injective he
  rw [Submodule.map_span, Submodule.map_top, hr]
  unfold twoGen
  rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
  have h1 : ∀ z, (e ∘ fun n : ℕ => ((c : Matrix (Fin d) (Fin d) F) ^ n).mulVec z) =
      fun n : ℕ => (g ^ n) (e z) :=
    fun z => funext fun n => chart_pow g e _ hg n z
  rw [h1, h1]

end NikolovSegal.KeyThm.T1.ClassNum
