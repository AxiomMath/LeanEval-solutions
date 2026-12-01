module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FieldExtForms

/-!
# O2b: twisted transfer for field structures on a symmetric space

BLUEPRINT-MSForms.md §3, node O2b, symmetric bilinear / quadratic case.  Let `E/K` be a
finite extension of finite fields, `τ` an involutive `K`-automorphism of `E`, `(V, B)` a
nondegenerate symmetric `K`-bilinear space and `ρ : E →ₐ[K] End_K V` with
`B(ρ x v, w) = B(v, ρ (τ x) w)` (`TwAdj`).  Then `B = Tr_{E/K} ∘ h` for a unique `τ`-sesquilinear
form `h` on `V` (as an `E`-space through `ρ`), hermitian for `τ`; this generalises
`FieldExtForms.lform`/`Bl` (the case `τ = 1`).  This is the `K`-algebra-automorphism version of
`Twist.lean`, convenient for symmetric `B`.

## Main definitions
* `TwAdj B τ ρ`: `ρ` is `τ`-adjoint for `B`.
* `hform`: the `τ`-sesquilinear `E`-form on `Tw ρ` with trace `B`.
* `Conj B ρ' ρ`: a `B`-isometry intertwining the two `E`-structures.

## Main results
* `trace_hform`, `hform_swap`, `hform_nondeg`: the trace, hermitian symmetry and non-degeneracy
  of `hform`.
* `nonempty_tw_equiv`: two `E`-structures on `V` give `E`-isomorphic spaces (same `E`-dimension).
* `conj_of_herm`: for `τ ≠ 1`, any two `τ`-adjoint structures are conjugate by an isometry
  (uniqueness of nondegenerate hermitian forms over a finite field, `FormsWitt.hermitian_equiv`).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.Twisted

open RandomGeneration RandomGeneration.FieldExtForms

variable {K : Type*} [Field K] [Finite K] {E : Type*} [Field E] [Algebra K E] [Finite E]
  {V : Type*} [AddCommGroup V] [Module K V]

/-- The trace is invariant under `K`-automorphisms. -/
theorem trace_aut (τ : E ≃ₐ[K] E) (y : E) : Algebra.trace K E (τ y) = Algebra.trace K E y := by
  haveI : FiniteDimensional K E := inferInstance
  apply (algebraMap K E).injective
  rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms]
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun f => rfl)

/-- `ρ` is `τ`-adjoint for `B`. -/
def TwAdj (B : LinearMap.BilinForm K V) (τ : E ≃ₐ[K] E) (ρ : E →ₐ[K] Module.End K V) : Prop :=
  ∀ x v w, B (ρ x v) w = B v (ρ (τ x) w)

variable {B : LinearMap.BilinForm K V} {τ : E ≃ₐ[K] E} {ρ : E →ₐ[K] Module.End K V}

/-- Under `τ`-adjointness, `lform B ρ v` is `τ`-semilinear in the second variable. -/
theorem lform_smul_right_tw (hτ : ∀ x, τ (τ x) = x) (hρ : TwAdj B τ ρ) (a : E) (v w : V) :
    lform B ρ v (ρ a w) = τ a * lform B ρ v w :=
  lform_eq B ρ fun x => by
    have h1 : B (ρ x v) (ρ a w) = B (ρ (τ a * x) v) w := by
      have := hρ (τ a) (ρ x v) w
      rw [hτ] at this
      rw [map_mul]
      exact this.symm
    rw [h1, ← lform_spec B ρ v w (τ a * x)]
    congr 1; ring

/-- For symmetric `B` and `τ`-adjoint `ρ`, `lform B ρ w v = τ (lform B ρ v w)` (hermitian symmetry). -/
theorem lform_swap (hτ : ∀ x, τ (τ x) = x) (hρ : TwAdj B τ ρ) (hs : ∀ u v, B u v = B v u)
    (v w : V) : lform B ρ w v = τ (lform B ρ v w) :=
  lform_eq B ρ fun x => by
    have h1 : B (ρ x w) v = B (ρ (τ x) v) w := by
      have := hρ (τ x) v w
      rw [hτ] at this
      rw [hs]; exact this.symm
    rw [h1, ← lform_spec B ρ v w (τ x), ← trace_aut τ (x * τ (lform B ρ v w)), map_mul, hτ]

variable (hτ : ∀ x, τ (τ x) = x) (hρ : TwAdj B τ ρ)
include hτ hρ

/-- The `τ`-sesquilinear `E`-form on `Tw ρ` whose trace is `B`. -/
noncomputable def hform : Tw ρ →ₗ[E] Tw ρ →ₛₗ[(τ.toRingEquiv : E →+* E)] E :=
  LinearMap.mk₂'ₛₗ (RingHom.id E) (τ.toRingEquiv : E →+* E)
    (fun v w : Tw ρ => lform B ρ (show V from v) (show V from w))
    (fun v v' w => lform_add_left (show V from v) (show V from v') (show V from w))
    (fun a v w => lform_smul_left a (show V from v) (show V from w))
    (fun v w w' => lform_add_right (show V from v) (show V from w) (show V from w'))
    (fun a v w => lform_smul_right_tw hτ hρ a (show V from v) (show V from w))

/-- `hform` is `lform` on the underlying vectors. -/
theorem hform_apply (v w : Tw ρ) : hform hτ hρ v w = lform B ρ (show V from v) (show V from w) :=
  rfl

/-- The trace of `hform v w` is `B v w`. -/
theorem trace_hform (v w : Tw ρ) : Algebra.trace K E (hform hτ hρ v w) = B v w := by
  have := lform_spec B ρ (show V from v) (show V from w) 1
  rw [map_one, Module.End.one_apply, one_mul] at this
  rw [hform_apply]; exact this

/-- `hform` is hermitian for `τ` when `B` is symmetric. -/
theorem hform_swap (hs : ∀ u v, B u v = B v u) (v w : Tw ρ) :
    hform hτ hρ w v = τ (hform hτ hρ v w) :=
  lform_swap hτ hρ hs (show V from v) (show V from w)

/-- `hform` is nondegenerate when the symmetric form `B` is. -/
theorem hform_nondeg (hB : B.Nondegenerate) (hs : ∀ u v, B u v = B v u) :
    (hform hτ hρ).Nondegenerate := by
  have hl : LinearMap.SeparatingLeft (hform hτ hρ) := by
    intro v hv
    apply hB.1 v
    intro w
    rw [← trace_hform hτ hρ v w, hv w, map_zero]
  refine ⟨hl, fun v hv => hl v fun w => ?_⟩
  have := hform_swap hτ hρ hs v w
  have h0 := hv w
  rw [h0] at this
  simpa using this.symm

omit hτ hρ in
/-- `V` has the same `E`-dimension for any two `E`-structures. -/
theorem nonempty_tw_equiv [Module.Finite K V] (ρ ρ' : E →ₐ[K] Module.End K V) :
    Nonempty (Tw ρ' ≃ₗ[E] Tw ρ) := by
  haveI : FiniteDimensional K E := inferInstance
  have hdim : ∀ ρ : E →ₐ[K] Module.End K V,
      Module.finrank E (Tw ρ) * Module.finrank K E = Module.finrank K V := by
    intro ρ
    haveI : FiniteDimensional E (Tw ρ) := Module.Finite.of_restrictScalars_finite K E (Tw ρ)
    rw [mul_comm]; exact Module.finrank_mul_finrank K E (Tw ρ)
  haveI : FiniteDimensional E (Tw ρ) := Module.Finite.of_restrictScalars_finite K E (Tw ρ)
  haveI : FiniteDimensional E (Tw ρ') := Module.Finite.of_restrictScalars_finite K E (Tw ρ')
  have hpos : 0 < Module.finrank K E := Module.finrank_pos
  exact ⟨LinearEquiv.ofFinrankEq _ _
    (Nat.eq_of_mul_eq_mul_right hpos ((hdim ρ').trans (hdim ρ).symm))⟩

/-- A `B`-isometry commuting with the `E`-actions (`g ∘ ρ' x = ρ x ∘ g`). -/
def Conj (B : LinearMap.BilinForm K V) (ρ' ρ : E →ₐ[K] Module.End K V) : Prop :=
  ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ x v, g (ρ' x v) = ρ x (g v)

variable {ρ' : E →ₐ[K] Module.End K V}

/-- If an `E`-linear isomorphism `e : Tw ρ' ≃ Tw ρ` carries `hform ρ'` to `hform ρ`, then `ρ'` and `ρ`
are `B`-conjugate. -/
theorem conj_of_hform_equiv (hρ' : TwAdj B τ ρ') (e : Tw ρ' ≃ₗ[E] Tw ρ)
    (he : ∀ v w, hform hτ hρ (e v) (e w) = hform hτ hρ' v w) : Conj B ρ' ρ := by
  refine ⟨e.restrictScalars K, fun (x y : Tw ρ') => ?_, fun x v => e.map_smul x v⟩
  have h1 := trace_hform hτ hρ (e x) (e y)
  have h2 : hform hτ hρ (e x) (e y) = hform hτ hρ' x y := he x y
  rw [h2, trace_hform hτ hρ'] at h1
  exact h1.symm

/-- Hermitian case (`τ ≠ 1`): any two `τ`-adjoint structures are conjugate by an isometry. -/
theorem conj_of_herm [Module.Finite K V] (hne : ∃ x, τ x ≠ x) (hB : B.Nondegenerate)
    (hs : ∀ u v, B u v = B v u) (hρ' : TwAdj B τ ρ') : Conj B ρ' ρ := by
  obtain ⟨e0⟩ := nonempty_tw_equiv ρ ρ'
  haveI : FiniteDimensional K E := inferInstance
  haveI : FiniteDimensional E (Tw ρ') := Module.Finite.of_restrictScalars_finite K E (Tw ρ')
  let B2 : Tw ρ' →ₗ[E] Tw ρ' →ₛₗ[(τ.toRingEquiv : E →+* E)] E :=
    LinearMap.mk₂'ₛₗ (RingHom.id E) (τ.toRingEquiv : E →+* E)
      (fun v w => hform hτ hρ (e0 v) (e0 w)) (by intros; simp only [map_add, LinearMap.add_apply]) (by intros; simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, RingHom.id_apply])
      (by intros; simp only [map_add]) (by intros; simp only [map_smulₛₗ, map_smul, LinearMap.smul_apply, RingHom.id_apply])
  have hne' : τ.toRingEquiv ≠ RingEquiv.refl E := fun h => by
    obtain ⟨x, hx⟩ := hne
    exact hx (congrArg (fun f : E ≃+* E => f x) h)
  have hB2 : B2.Nondegenerate := by
    have h := hform_nondeg hτ hρ hB hs
    have hl : LinearMap.SeparatingLeft B2 := by
      intro v hv
      have : e0 v = 0 := h.1 _ fun w => by
        have h' : hform hτ hρ (e0 v) (e0 (e0.symm w)) = 0 := hv (e0.symm w)
        simpa using h'
      simpa using this
    refine ⟨hl, fun v hv => hl v fun w => ?_⟩
    show hform hτ hρ (e0 v) (e0 w) = 0
    have h2 : hform hτ hρ (e0 w) (e0 v) = 0 := hv w
    rw [hform_swap hτ hρ hs, h2, map_zero]
  obtain ⟨g, hg⟩ := FormsWitt.hermitian_equiv τ.toRingEquiv hτ hne' (hform_nondeg hτ hρ' hB hs) hB2
    (fun x y => hform_swap hτ hρ' hs x y) (fun x y => hform_swap hτ hρ hs (e0 x) (e0 y))
  refine conj_of_hform_equiv hτ hρ hρ' (g.symm.trans e0) fun v w => ?_
  have h3 : hform hτ hρ (e0 (g.symm v)) (e0 (g.symm w)) =
      hform hτ hρ' (g (g.symm v)) (g (g.symm w)) := hg _ _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h3
  exact h3

end NikolovSegal.MS.Forms.Twisted
