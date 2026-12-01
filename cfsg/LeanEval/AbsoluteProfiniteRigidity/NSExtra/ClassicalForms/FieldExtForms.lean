module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FormsWitt

/-!
# Field-extension structures on a symmetric bilinear space over a finite field

Let `(V, B)` be a nondegenerate symmetric bilinear space over a finite field `K` of odd
characteristic and `L/K` a finite field extension.  A `K`-algebra map `ρ : L → End_K V` with
`B(ρ x v, w) = B(v, ρ x w)` (a *self-adjoint* embedding) makes `V` an `L`-space, and `B` is the
trace of a unique nondegenerate symmetric `L`-bilinear form.  By the classification of symmetric
forms over `L` (`FormsWitt.symmetric_two_classes`), among any three self-adjoint embeddings two are
conjugate by an isometry of `(V, B)`: `exists_intertwine`.
-/

@[expose] public section

namespace RandomGeneration

namespace FieldExtForms

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  {V : Type*} [AddCommGroup V] [Module K V]

/-- `ρ` is self-adjoint for `B`. -/
def SelfAdj (B : LinearMap.BilinForm K V) (ρ : L →ₐ[K] Module.End K V) : Prop :=
  ∀ x v w, B (ρ x v) w = B v (ρ x w)

/-- `V` regarded as an `L`-module through `ρ`. -/
def Tw (_ρ : L →ₐ[K] Module.End K V) : Type _ := V

instance (ρ : L →ₐ[K] Module.End K V) : AddCommGroup (Tw ρ) := inferInstanceAs (AddCommGroup V)
instance (ρ : L →ₐ[K] Module.End K V) : Module K (Tw ρ) := inferInstanceAs (Module K V)
instance (ρ : L →ₐ[K] Module.End K V) : Module L (Tw ρ) :=
  Module.compHom V (ρ : L →+* Module.End K V)

theorem Tw.smul_def (ρ : L →ₐ[K] Module.End K V) (x : L) (v : Tw ρ) :
    x • v = (ρ x v : V) := rfl

instance (ρ : L →ₐ[K] Module.End K V) [Module.Finite K V] : Module.Finite K (Tw ρ) :=
  inferInstanceAs (Module.Finite K V)

instance (ρ : L →ₐ[K] Module.End K V) : IsScalarTower K L (Tw ρ) :=
  ⟨fun c x v => by
    show ρ (c • x) v = c • ρ x v
    rw [map_smul]; rfl⟩

section Trace

variable [Finite K] [Finite L]

theorem exists_dual (f : L →ₗ[K] K) : ∃ c : L, ∀ x, Algebra.trace K L (x * c) = f x := by
  haveI : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hnd := traceForm_nondegenerate K L
  refine ⟨((Algebra.traceForm K L).toDual hnd).symm f, fun x => ?_⟩
  have := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) (f := f) (v := x)
  rw [Algebra.traceForm_apply] at this
  rw [mul_comm]; exact this

theorem eq_of_trace_eq {c c' : L} (h : ∀ x, Algebra.trace K L (x * c) = Algebra.trace K L (x * c')) :
    c = c' := by
  haveI : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hnd := traceForm_nondegenerate K L
  have : c - c' = 0 := hnd.1 (c - c') fun y => by
    rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, h, sub_self]
  exact sub_eq_zero.1 this

variable (B : LinearMap.BilinForm K V) (ρ : L →ₐ[K] Module.End K V)

/-- The linear functional `x ↦ B(ρ x v, w)`. -/
def fnl (v w : V) : L →ₗ[K] K where
  toFun x := B (ρ x v) w
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

/-- The `L`-valued form whose trace is `B` (twisted by `ρ`). -/
noncomputable def lform (v w : V) : L := Classical.choose (exists_dual (fnl B ρ v w))

theorem lform_spec (v w : V) (x : L) : Algebra.trace K L (x * lform B ρ v w) = B (ρ x v) w :=
  Classical.choose_spec (exists_dual (fnl B ρ v w)) x

theorem lform_eq {v w : V} {c : L} (h : ∀ x, Algebra.trace K L (x * c) = B (ρ x v) w) :
    lform B ρ v w = c :=
  eq_of_trace_eq fun x => by rw [lform_spec, h]

variable {B ρ}

theorem lform_add_left (v v' w : V) : lform B ρ (v + v') w = lform B ρ v w + lform B ρ v' w :=
  lform_eq B ρ fun x => by rw [mul_add, map_add, lform_spec, lform_spec, map_add, map_add,
    LinearMap.add_apply]

theorem lform_add_right (v w w' : V) : lform B ρ v (w + w') = lform B ρ v w + lform B ρ v w' :=
  lform_eq B ρ fun x => by rw [mul_add, map_add, lform_spec, lform_spec, map_add]

theorem lform_smul_left (a : L) (v w : V) : lform B ρ (ρ a v) w = a * lform B ρ v w :=
  lform_eq B ρ fun x => by
    rw [← mul_assoc, lform_spec]
    simp [map_mul]

theorem lform_smul_right (hρ : SelfAdj B ρ) (a : L) (v w : V) :
    lform B ρ v (ρ a w) = a * lform B ρ v w :=
  lform_eq B ρ fun x => by
    rw [← mul_assoc, lform_spec, ← hρ a (ρ x v) w]
    simp [map_mul, mul_comm]

theorem lform_comm (hρ : SelfAdj B ρ) (hs : B.IsSymm) (v w : V) :
    lform B ρ v w = lform B ρ w v :=
  lform_eq B ρ fun x => by
    rw [lform_spec, hρ]; exact (hs.eq _ _).symm

variable (hρ : SelfAdj B ρ)

/-- The `L`-bilinear form on `Tw ρ` whose trace is `B`. -/
noncomputable def Bl (hρ : SelfAdj B ρ) : LinearMap.BilinForm L (Tw ρ) :=
  LinearMap.mk₂ L (fun v w : Tw ρ => lform B ρ (show V from v) (show V from w))
    (fun v v' w => lform_add_left (show V from v) (show V from v') (show V from w))
    (fun a v w => lform_smul_left a (show V from v) (show V from w))
    (fun v w w' => lform_add_right (show V from v) (show V from w) (show V from w'))
    (fun a v w => lform_smul_right hρ a (show V from v) (show V from w))

theorem Bl_apply (v w : Tw ρ) : Bl hρ v w = lform B ρ (show V from v) (show V from w) := rfl

theorem trace_Bl (v w : Tw ρ) : Algebra.trace K L (Bl hρ v w) = B v w := by
  have := lform_spec B ρ (show V from v) (show V from w) 1
  rw [map_one, Module.End.one_apply, one_mul] at this
  rw [Bl_apply]; exact this

theorem Bl_symm (hs : B.IsSymm) : (Bl hρ).IsSymm :=
  ⟨fun v w => lform_comm hρ hs (show V from v) (show V from w)⟩

theorem Bl_nondeg (hB : B.Nondegenerate) (hs : B.IsSymm) : (Bl hρ).Nondegenerate := by
  have hl : LinearMap.SeparatingLeft (Bl hρ) := by
    intro v hv
    apply hB.1 v
    intro w
    rw [← trace_Bl hρ v w, hv w, map_zero]
  refine ⟨hl, fun v hv => hl v fun w => ?_⟩
  rw [(Bl_symm hρ hs).eq]; exact hv w

/-- `g` is an isometry of `B` conjugating `ρ'` to `ρ`: `g ∘ ρ' x = ρ x ∘ g`. -/
def Conj (B : LinearMap.BilinForm K V) (ρ' ρ : L →ₐ[K] Module.End K V) : Prop :=
  ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ x v, g (ρ' x v) = ρ x (g v)

variable {hρ} in
theorem conj_of_equiv {ρ' : L →ₐ[K] Module.End K V} (hρ' : SelfAdj B ρ')
    (e : Tw ρ' ≃ₗ[L] Tw ρ) (he : ∀ v w, Bl hρ (e v) (e w) = Bl hρ' v w) : Conj B ρ' ρ := by
  let g : V ≃ₗ[K] V := e.restrictScalars K
  refine ⟨g, fun x y => ?_, fun x v => ?_⟩
  · have h1 := trace_Bl hρ (e x) (e y)
    have h2 := trace_Bl hρ' x y
    have h3 := he x y
    rw [h3] at h1
    exact h1.symm.trans h2
  · exact e.map_smul x v

/-- The transported form on a model space `W`. -/
noncomputable def Cf {W : Type*} [AddCommGroup W] [Module L W] (hρ : SelfAdj B ρ)
    (e : Tw ρ ≃ₗ[L] W) : LinearMap.BilinForm L W :=
  (Bl hρ).compl₁₂ (e.symm : W →ₗ[L] Tw ρ) (e.symm : W →ₗ[L] Tw ρ)

theorem Cf_apply {W : Type*} [AddCommGroup W] [Module L W] (hρ : SelfAdj B ρ)
    (e : Tw ρ ≃ₗ[L] W) (x y : W) : Cf hρ e x y = Bl hρ (e.symm x) (e.symm y) := rfl

theorem Cf_nondeg {W : Type*} [AddCommGroup W] [Module L W] (hρ : SelfAdj B ρ)
    (e : Tw ρ ≃ₗ[L] W) (hB : B.Nondegenerate) (hs : B.IsSymm) : (Cf hρ e).Nondegenerate := by
  have hl : LinearMap.SeparatingLeft (Cf hρ e) := by
    intro v hv
    have : e.symm v = 0 := (Bl_nondeg hρ hB hs).1 _ fun w => by
      have := hv (e w)
      rw [Cf_apply] at this
      simpa using this
    simpa using this
  refine ⟨hl, fun v hv => hl v fun w => ?_⟩
  rw [Cf_apply, (Bl_symm hρ hs).eq, ← Cf_apply]; exact hv w

theorem Cf_symm {W : Type*} [AddCommGroup W] [Module L W] (hρ : SelfAdj B ρ)
    (e : Tw ρ ≃ₗ[L] W) (hs : B.IsSymm) : (Cf hρ e).IsSymm :=
  ⟨fun x y => (Bl_symm hρ hs).eq _ _⟩

theorem conj_of_biEquiv {W : Type*} [AddCommGroup W] [Module L W] {ρ' : L →ₐ[K] Module.End K V}
    (hρ' : SelfAdj B ρ') (e : Tw ρ ≃ₗ[L] W) (e' : Tw ρ' ≃ₗ[L] W)
    (h : FormsWitt.BilinEquiv (Cf hρ e) (Cf hρ' e')) : Conj B ρ' ρ := by
  obtain ⟨T, hT⟩ := h
  refine conj_of_equiv (hρ := hρ) hρ' (e'.trans (T.trans e.symm)) fun v w => ?_
  have := hT (e' v) (e' w)
  rw [Cf_apply, Cf_apply] at this
  simpa using this.symm

/-- Among three self-adjoint embeddings of the finite field `L` into `End_K V`, two are conjugate
by an isometry of `B`. -/
theorem exists_intertwine [Module.Finite K V] (h2 : (2 : K) ≠ 0) (hB : B.Nondegenerate)
    (hs : B.IsSymm) {ρ₁ ρ₂ ρ₃ : L →ₐ[K] Module.End K V} (h₁ : SelfAdj B ρ₁)
    (h₂ : SelfAdj B ρ₂) (h₃ : SelfAdj B ρ₃) :
    Conj B ρ₂ ρ₁ ∨ Conj B ρ₃ ρ₁ ∨ Conj B ρ₃ ρ₂ := by
  haveI : FiniteDimensional K L := inferInstance
  have hdim : ∀ ρ : L →ₐ[K] Module.End K V, Module.finrank L (Tw ρ) = Module.finrank L (Tw ρ₁) := by
    intro ρ
    haveI : FiniteDimensional L (Tw ρ) := Module.Finite.of_restrictScalars_finite K L (Tw ρ)
    haveI : FiniteDimensional L (Tw ρ₁) := Module.Finite.of_restrictScalars_finite K L (Tw ρ₁)
    have a := Module.finrank_mul_finrank K L (Tw ρ)
    have b := Module.finrank_mul_finrank K L (Tw ρ₁)
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    have : Module.finrank K (Tw ρ) = Module.finrank K (Tw ρ₁) := rfl
    rw [this, ← b] at a
    exact (Nat.eq_of_mul_eq_mul_left hpos a)
  haveI : FiniteDimensional L (Tw ρ₁) := Module.Finite.of_restrictScalars_finite K L (Tw ρ₁)
  let e₂ : Tw ρ₂ ≃ₗ[L] Tw ρ₁ := haveI : FiniteDimensional L (Tw ρ₂) :=
    Module.Finite.of_restrictScalars_finite K L (Tw ρ₂)
    LinearEquiv.ofFinrankEq _ _ (hdim ρ₂)
  let e₃ : Tw ρ₃ ≃ₗ[L] Tw ρ₁ := haveI : FiniteDimensional L (Tw ρ₃) :=
    Module.Finite.of_restrictScalars_finite K L (Tw ρ₃)
    LinearEquiv.ofFinrankEq _ _ (hdim ρ₃)
  rcases FormsWitt.symmetric_two_classes (K := L) (V := Tw ρ₁)
    (by
      have : (2 : L) ≠ 0 := by
        intro h
        apply h2
        have : algebraMap K L 2 = 0 := by rw [map_ofNat]; exact h
        exact (map_eq_zero (algebraMap K L)).1 this
      exact this)
    (Cf_nondeg h₁ (LinearEquiv.refl L _) hB hs) (Cf_nondeg h₂ e₂ hB hs) (Cf_nondeg h₃ e₃ hB hs)
    (Cf_symm h₁ _ hs) (Cf_symm h₂ _ hs) (Cf_symm h₃ _ hs) with h | h | h
  · exact Or.inl (conj_of_biEquiv h₁ h₂ (LinearEquiv.refl L _) e₂ h)
  · exact Or.inr (Or.inl (conj_of_biEquiv h₁ h₃ (LinearEquiv.refl L _) e₃ h))
  · exact Or.inr (Or.inr (conj_of_biEquiv h₂ h₃ e₂ e₃ h))

end Trace

end FieldExtForms

end RandomGeneration
