module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FormsWitt
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FieldExtForms

/-!
# O2a: isometry of forms with a field action (abstract part of `exists_pieceIso_fixed`)

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (fixed, i.e. self-adjoint, pieces `V_e` with
`e = e*`: "`B|V_e = Tr∘h_e` with `h_e` an `F_e`-form, at most one isometry class per type").

Let `F` be a finite extension of the finite field `K`, `W` a finite `K`-space on which `F` acts
through `ρ : F →ₐ[K] End_K W`, and `B` a nondegenerate alternating/hermitian `σ`-form on `W` for
which `ρ` has an adjoint involution `τ` : `B (ρ c x) y = B x (ρ (τ c) y)`.  Then `B` is
`Tr_{F/K}` of a nondegenerate `τ`-sesquilinear `F`-form `hfun ρ B` (alternating, hermitian or
skew-hermitian), and over a finite field such forms form one isometry class
(`FormsWitt.alternating_equiv`, `FormsWitt.hermitian_equiv`).  Consequently two such data with the
same `(F, τ, dim)` are isometric by a map intertwining the `F`-actions
(`exists_fieldLinear_isom_of_forms`, `exists_isom_semilinear`).

## Source

The classification of nondegenerate forms over finite fields is imported from team 27's
`FormsWitt.lean` (`Submission/NSExtra/ClassicalForms/FormsWitt.lean`) and `ClassicalForms/FieldExtForms.lean` (`exists_dual`,
`eq_of_trace_eq`, `Tw`).

## References

* Witt's theorem / classification of alternating and hermitian forms over finite fields (e.g.
  Kleidman–Liebeck, Chapter 2; Wall, *On the conjugacy classes in the unitary, symplectic and
  orthogonal groups*, J. Austral. Math. Soc. 3 (1963)).
* M. Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984).
* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

/-- `B` is alternating (`σ = id`) or hermitian (`σ` a nontrivial involution), on an abstract
space. -/
def IsAltOrHermOn {W : Type*} [AddCommGroup W] [Module K W] (σ : K →+* K)
    (B : W →ₗ[K] W →ₛₗ[σ] K) : Prop :=
  (σ = RingHom.id K ∧ ∀ u, B u u = 0) ∨
    (σ ≠ RingHom.id K ∧ (∀ x, σ (σ x) = x) ∧ ∀ u v, B v u = σ (B u v))

section Sesq

open RandomGeneration RandomGeneration.FieldExtForms

/-- A raw nondegenerate `τ`-sesquilinear form on an `F`-module. -/
structure IsNdSesq {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    (τ : F →+* F) (h : W → W → F) : Prop where
  add_left : ∀ x x' y, h (x + x') y = h x y + h x' y
  add_right : ∀ x y y', h x (y + y') = h x y + h x y'
  smul_left : ∀ (a : F) x y, h (a • x) y = a * h x y
  smul_right : ∀ (a : F) x y, h x (a • y) = τ a * h x y
  nd_left : ∀ x, (∀ y, h x y = 0) → x = 0
  nd_right : ∀ y, (∀ x, h x y = 0) → y = 0

/-- The bundled sesquilinear form of an `IsNdSesq`. -/
def IsNdSesq.lin {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    {τ : F →+* F} {h : W → W → F} (H : IsNdSesq τ h) : W →ₗ[F] W →ₛₗ[τ] F :=
  LinearMap.mk₂'ₛₗ (RingHom.id F) τ h H.add_left (fun a x y => by simpa using H.smul_left a x y)
    H.add_right H.smul_right

/-- The bundled form `H.lin` of a raw nondegenerate sesquilinear form is nondegenerate. -/
theorem IsNdSesq.lin_nondeg {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    {τ : F →+* F} {h : W → W → F} (H : IsNdSesq τ h) : H.lin.Nondegenerate :=
  ⟨H.nd_left, H.nd_right⟩

/-- Two nondegenerate alternating forms on a finite-dimensional space over a field are isometric (the
classification of symplectic spaces, here `FormsWitt.alternating_equiv`). -/
theorem IsNdSesq.exists_equiv_alt {F : Type*} [Field F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {h h' : W → W → F}
    (H : IsNdSesq (RingHom.id F) h) (H' : IsNdSesq (RingHom.id F) h')
    (hA : ∀ x, h x x = 0) (hA' : ∀ x, h' x x = 0) :
    ∃ g : W ≃ₗ[F] W, ∀ x y, h' x y = h (g x) (g y) := by
  obtain ⟨g, hg⟩ := FormsWitt.alternating_equiv (B := (H.lin : LinearMap.BilinForm F W))
    (B' := (H'.lin : LinearMap.BilinForm F W)) H.lin_nondeg H'.lin_nondeg
    (fun x => hA x) (fun x => hA' x)
  exact ⟨g, hg⟩

/-- Over a finite field, two nondegenerate `τ`-hermitian forms (`τ` a nontrivial involution) on the
same finite-dimensional space are isometric (`FormsWitt.hermitian_equiv`). -/
theorem IsNdSesq.exists_equiv_herm {F : Type*} [Field F] [Finite F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {τ : F →+* F} (hτ : ∀ c, τ (τ c) = c)
    (hne : τ ≠ RingHom.id F) {h h' : W → W → F}
    (H : IsNdSesq τ h) (H' : IsNdSesq τ h')
    (hh : ∀ x y, h y x = τ (h x y)) (hh' : ∀ x y, h' y x = τ (h' x y)) :
    ∃ g : W ≃ₗ[F] W, ∀ x y, h' x y = h (g x) (g y) := by
  let τe : F ≃+* F := { τ with invFun := τ, left_inv := hτ, right_inv := hτ }
  have hne' : τe ≠ RingEquiv.refl F := by
    intro e
    apply hne
    ext x
    exact DFunLike.congr_fun e x
  obtain ⟨g, hg⟩ := FormsWitt.hermitian_equiv (V := W) τe hτ hne'
    (B := (H.lin : W →ₗ[F] W →ₛₗ[(τe : F →+* F)] F))
    (B' := (H'.lin : W →ₗ[F] W →ₛₗ[(τe : F →+* F)] F)) H.lin_nondeg H'.lin_nondeg hh hh'
  exact ⟨g, hg⟩

/-- Over a finite field, two nondegenerate skew-`τ`-hermitian forms (`τ` a nontrivial involution) on
the same space are isometric: multiply by `δ = a - τ a` (so `τ δ = -δ`) to reduce to the hermitian
case. -/
theorem IsNdSesq.exists_equiv_skew {F : Type*} [Field F] [Finite F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {τ : F →+* F} (hτ : ∀ c, τ (τ c) = c)
    (hne : τ ≠ RingHom.id F) {h h' : W → W → F}
    (H : IsNdSesq τ h) (H' : IsNdSesq τ h')
    (hh : ∀ x y, h y x = -τ (h x y)) (hh' : ∀ x y, h' y x = -τ (h' x y)) :
    ∃ g : W ≃ₗ[F] W, ∀ x y, h' x y = h (g x) (g y) := by
  obtain ⟨a, ha⟩ : ∃ a, τ a ≠ a := by
    by_contra hcon
    push Not at hcon
    exact hne (RingHom.ext hcon)
  set δ : F := a - τ a with hδ
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hτδ : τ δ = -δ := by rw [hδ, map_sub, hτ]; ring
  have key : ∀ {k : W → W → F}, IsNdSesq τ k → (∀ x y, k y x = -τ (k x y)) →
      IsNdSesq τ (fun x y => δ * k x y) ∧ ∀ x y, δ * k y x = τ (δ * k x y) := by
    intro k Hk hk
    refine ⟨⟨fun x x' y => by rw [Hk.add_left, mul_add], fun x y y' => by rw [Hk.add_right, mul_add],
      fun c x y => by rw [Hk.smul_left]; ring, fun c x y => by rw [Hk.smul_right]; ring,
      fun x hx => Hk.nd_left x fun y => ?_, fun y hy => Hk.nd_right y fun x => ?_⟩, fun x y => ?_⟩
    · exact (mul_eq_zero.1 (hx y)).resolve_left hδ0
    · exact (mul_eq_zero.1 (hy x)).resolve_left hδ0
    · rw [hk, map_mul, hτδ]; ring
  obtain ⟨K1, K2⟩ := key H hh
  obtain ⟨K1', K2'⟩ := key H' hh'
  obtain ⟨g, hg⟩ := K1.exists_equiv_herm hτ hne K1' K2 K2'
  exact ⟨g, fun x y => (mul_right_inj' hδ0).1 (hg x y)⟩

end Sesq

section Construct

open RandomGeneration RandomGeneration.FieldExtForms

variable {F : Type} [Field F] [Algebra K F] [Finite F]
  {W : Type} [AddCommGroup W] [Module K W]

/-- The `K`-linear functional `x ↦ B (ρ x v) w` on `F`. -/
def fnlB (ρ : F →ₐ[K] Module.End K W) (B : W →ₗ[K] W →ₛₗ[σ] K) (v w : W) : F →ₗ[K] K where
  toFun x := B (ρ x v) w
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

/-- The `F`-valued form with `Tr_{F/K} (c * hfun v w) = B (c • v) w`. -/
noncomputable def hfun (ρ : F →ₐ[K] Module.End K W) (B : W →ₗ[K] W →ₛₗ[σ] K) (v w : W) : F :=
  Classical.choose (exists_dual (fnlB ρ B v w))

variable (ρ : F →ₐ[K] Module.End K W) (B : W →ₗ[K] W →ₛₗ[σ] K)

/-- Defining property of `hfun`: `Tr_{F/K} (x * hfun ρ B v w) = B (ρ x v) w` for all `x : F`. -/
theorem hfun_spec (v w : W) (x : F) :
    Algebra.trace K F (x * hfun ρ B v w) = B (ρ x v) w :=
  Classical.choose_spec (exists_dual (fnlB ρ B v w)) x

variable {ρ B}

/-- The value `hfun ρ B v w` is the unique `c : F` with `Tr_{F/K} (x * c) = B (ρ x v) w` for all `x`
(nondegeneracy of the trace form). -/
theorem hfun_eq {v w : W} {c : F}
    (h : ∀ x, Algebra.trace K F (x * c) = B (ρ x v) w) : hfun ρ B v w = c :=
  eq_of_trace_eq fun x => by rw [hfun_spec, h]

/-- Specialising `hfun_spec` to `x = 1`: `Tr_{F/K} (hfun ρ B v w) = B v w`. -/
theorem trace_hfun_one (v w : W) : Algebra.trace K F (hfun ρ B v w) = B v w := by
  have := hfun_spec ρ B v w 1
  rwa [one_mul, map_one, Module.End.one_apply] at this

/-- `hfun ρ B` is additive in the first argument. -/
theorem hfun_add_left (v v' w : W) : hfun ρ B (v + v') w = hfun ρ B v w + hfun ρ B v' w :=
  hfun_eq fun x => by
    rw [mul_add, map_add, hfun_spec, hfun_spec, map_add, map_add, LinearMap.add_apply]

/-- `hfun ρ B` is additive in the second argument. -/
theorem hfun_add_right (v w w' : W) : hfun ρ B v (w + w') = hfun ρ B v w + hfun ρ B v w' :=
  hfun_eq fun x => by rw [mul_add, map_add, hfun_spec, hfun_spec, map_add]

/-- `hfun ρ B` is `F`-linear in the first argument: `hfun (ρ a v) w = a * hfun v w`. -/
theorem hfun_smul_left (a : F) (v w : W) : hfun ρ B (ρ a v) w = a * hfun ρ B v w :=
  hfun_eq fun x => by
    rw [← mul_assoc, hfun_spec]
    simp [map_mul]

/-- If `τ` is the adjoint involution of the `F`-action, `hfun ρ B` is `τ`-semilinear in the second
argument: `hfun v (ρ c w) = τ c * hfun v w`. -/
theorem hfun_smul_right (τ : F →+* F) (hτ : ∀ c, τ (τ c) = c)
    (a : ∀ c x y, B (ρ c x) y = B x (ρ (τ c) y)) (c : F) (v w : W) :
    hfun ρ B v (ρ c w) = τ c * hfun ρ B v w :=
  hfun_eq fun x => by
    rw [← mul_assoc, hfun_spec, mul_comm x, map_mul, Module.End.mul_apply, a (τ c) (ρ x v) w, hτ]

/-- For a field automorphism `τ` of the finite field `F` extending `σ` on `K`, `Tr_{F/K} (τ z) = σ
(Tr_{F/K} z)`. -/
theorem trace_comp [Module.Finite K F] (τ : F →+* F)
    (hτK : ∀ a : K, τ (algebraMap K F a) = algebraMap K F (σ a)) (z : F) :
    Algebra.trace K F (τ z) = σ (Algebra.trace K F z) := by
  apply (algebraMap K F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, ← hτK, FiniteField.algebraMap_trace_eq_sum_pow,
    map_sum]
  simp [map_pow]

/-- If `B` is `σ`-hermitian and `τ` is the adjoint involution of the `F`-action extending `σ`, then
`hfun ρ B` is `τ`-hermitian: `hfun y x = τ (hfun x y)`. -/
theorem hfun_herm [Module.Finite K F] (τ : F →+* F) (hτ : ∀ c, τ (τ c) = c)
    (hτK : ∀ a : K, τ (algebraMap K F a) = algebraMap K F (σ a))
    (a : ∀ c x y, B (ρ c x) y = B x (ρ (τ c) y)) (hh : ∀ u v, B v u = σ (B u v)) (x y : W) :
    hfun ρ B y x = τ (hfun ρ B x y) := by
  refine hfun_eq fun d => ?_
  have e1 : d * τ (hfun ρ B x y) = τ (τ d * hfun ρ B x y) := by rw [map_mul, hτ]
  have h1 := a (τ d) x y
  rw [hτ] at h1
  rw [e1, trace_comp τ hτK, hfun_spec, h1]
  exact (hh x (ρ d y)).symm

/-- General fact: a (semi)bilinear form `B` with `B u u = 0` for all `u` is skew-symmetric, `B v u = -
B u v` (polarise `u + v`). -/
theorem skew_of_alt (hA : ∀ u, B u u = 0) (u v : W) : B v u = - B u v := by
  have := hA (u + v)
  simp only [map_add, LinearMap.add_apply, hA u, hA v] at this
  linear_combination this

/-- If `B` is alternating (`σ = id`) and `τ` is the adjoint involution, then `hfun ρ B` is
skew-hermitian: `hfun y x = - τ (hfun x y)`. -/
theorem hfun_skew [Module.Finite K F] (hσ : σ = RingHom.id K) (τ : F →+* F)
    (hτ : ∀ c, τ (τ c) = c)
    (hτK : ∀ a : K, τ (algebraMap K F a) = algebraMap K F (σ a))
    (a : ∀ c x y, B (ρ c x) y = B x (ρ (τ c) y)) (hA : ∀ u, B u u = 0) (x y : W) :
    hfun ρ B y x = - τ (hfun ρ B x y) := by
  subst hσ
  refine hfun_eq fun d => ?_
  have e1 : d * -τ (hfun ρ B x y) = -τ (τ d * hfun ρ B x y) := by rw [map_mul, hτ]; ring
  have h1 := a (τ d) x y
  rw [hτ] at h1
  rw [e1, map_neg, trace_comp τ hτK, hfun_spec, h1, skew_of_alt hA x (ρ d y)]
  simp

/-- If `B` is alternating and `F` acts self-adjointly (`τ = id`), then `hfun ρ B x x = 0`, so `hfun ρ
B` is alternating (the characteristic `2` case uses `Tr (d · hfun x x)` vanishing to force `hfun x
x = 0`). -/
theorem hfun_alt_self (hA : ∀ u, B u u = 0) (a : ∀ c x y, B (ρ c x) y = B x (ρ c y)) (x : W) :
    hfun ρ B x x = 0 := by
  refine hfun_eq fun d => ?_
  rw [mul_zero, map_zero]
  by_cases h2 : (2 : K) = 0
  · have h2F : (2 : F) = 0 := by
      have : algebraMap K F 2 = 0 := by rw [h2, map_zero]
      rwa [map_ofNat] at this
    obtain ⟨s, rfl⟩ := FormsWitt.Sym.exists_mul_self h2F d
    rw [map_mul, Module.End.mul_apply, a s (ρ s x) x]
    exact (hA _).symm
  · have h1 := a d x x
    have h3 := skew_of_alt hA (ρ d x) x
    have : (2 : K) * B (ρ d x) x = 0 := by linear_combination h1 + h3
    exact ((mul_eq_zero.1 this).resolve_left h2).symm

/-- `hfun ρ B` is a nondegenerate `τ`-sesquilinear `F`-form (`IsNdSesq`) on `W` viewed as an
`F`-module (`Tw ρ`) when `B` is nondegenerate. -/
theorem hfun_isNdSesq (τ : F →+* F) (hτ : ∀ c, τ (τ c) = c) (hn : B.Nondegenerate)
    (a : ∀ c x y, B (ρ c x) y = B x (ρ (τ c) y)) :
    IsNdSesq (W := Tw ρ) τ (fun x y => hfun ρ B x y) where
  add_left x x' y := hfun_add_left x x' y
  add_right x y y' := hfun_add_right x y y'
  smul_left c x y := hfun_smul_left c x y
  smul_right c x y := hfun_smul_right τ hτ a c x y
  nd_left x hx := hn.1 x fun y => by
    have := trace_hfun_one (ρ := ρ) (B := B) x y
    rw [show hfun ρ B x y = 0 from hx y, map_zero] at this
    exact this.symm
  nd_right y hy := hn.2 y fun x => by
    have := trace_hfun_one (ρ := ρ) (B := B) x y
    rw [show hfun ρ B x y = 0 from hy x, map_zero] at this
    exact this.symm

/-- If `σ = id`, a form satisfying `IsAltOrHermOn` is alternating. -/
theorem alt_of_isAltOrHerm {W : Type*} [AddCommGroup W] [Module K W] {B : W →ₗ[K] W →ₛₗ[σ] K}
    (hB : IsAltOrHermOn σ B) (hσ : σ = RingHom.id K) : ∀ u, B u u = 0 := by
  rcases hB with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd hσ h

/-- If `σ ≠ id`, a form satisfying `IsAltOrHermOn` is `σ`-hermitian: `B v u = σ (B u v)`. -/
theorem herm_of_isAltOrHerm {W : Type*} [AddCommGroup W] [Module K W] {B : W →ₗ[K] W →ₛₗ[σ] K}
    (hB : IsAltOrHermOn σ B) (hσ : σ ≠ RingHom.id K) : ∀ u v, B v u = σ (B u v) := by
  rcases hB with ⟨h, _⟩ | ⟨_, _, h⟩
  · exact absurd h hσ
  · exact h

end Construct

/-- **Single-field classification.**  Two nondegenerate alternating/hermitian forms on the same
`F`-space `W`, both having the adjoint involution `τ` on `F`, differ by an `F`-linear
automorphism of `W`.  (Via the trace forms `h` with `Tr (c * h x y) = B (c • x) y`, which are
alternating (`τ = id`), `τ`-hermitian, or skew-hermitian (`σ = id`, `τ ≠ id`; multiply by
`δ = a - τ a`).) -/
theorem exists_fieldLinear_isom_of_forms {F : Type} [Field F] [Algebra K F] [Module.Finite K F]
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : F →ₐ[K] Module.End K W) (τ : F →+* F) (hτ : ∀ c, τ (τ c) = c)
    (hτK : ∀ a : K, τ (algebraMap K F a) = algebraMap K F (σ a))
    (B B' : W →ₗ[K] W →ₛₗ[σ] K) (hB : IsAltOrHermOn σ B) (hB' : IsAltOrHermOn σ B')
    (hn : B.Nondegenerate) (hn' : B'.Nondegenerate)
    (a : ∀ c x y, B (ρ c x) y = B x (ρ (τ c) y))
    (a' : ∀ c x y, B' (ρ c x) y = B' x (ρ (τ c) y)) :
    ∃ g : W ≃ₗ[K] W, (∀ c x, g (ρ c x) = ρ c (g x)) ∧ ∀ x y, B' x y = B (g x) (g y) := by
  haveI : Finite F := Module.finite_of_finite K
  haveI : FiniteDimensional F (RandomGeneration.FieldExtForms.Tw ρ) :=
    Module.Finite.of_restrictScalars_finite K F _
  have H := hfun_isNdSesq τ hτ hn a
  have H' := hfun_isNdSesq τ hτ hn' a'
  suffices key : ∃ g : RandomGeneration.FieldExtForms.Tw ρ ≃ₗ[F] RandomGeneration.FieldExtForms.Tw ρ,
      ∀ x y : RandomGeneration.FieldExtForms.Tw ρ, hfun ρ B' x y = hfun ρ B (g x) (g y) by
    obtain ⟨g, hg⟩ := key
    refine ⟨g.restrictScalars K, fun c x => g.map_smul c x, fun x y => ?_⟩
    rw [← trace_hfun_one (ρ := ρ) (B := B') x y, hg x y]
    exact trace_hfun_one (ρ := ρ) (B := B) (g x) (g y)
  by_cases hτid : τ = RingHom.id F
  · have hσ : σ = RingHom.id K := RingHom.ext fun c =>
      (algebraMap K F).injective (by simpa [hτid] using (hτK c).symm)
    subst hτid
    exact H.exists_equiv_alt H'
      (fun x => hfun_alt_self (alt_of_isAltOrHerm hB hσ) (fun c x y => a c x y) x)
      (fun x => hfun_alt_self (alt_of_isAltOrHerm hB' hσ) (fun c x y => a' c x y) x)
  · by_cases hσ : σ = RingHom.id K
    · exact H.exists_equiv_skew hτ hτid H'
        (fun x y => hfun_skew hσ τ hτ hτK a (alt_of_isAltOrHerm hB hσ) x y)
        (fun x y => hfun_skew hσ τ hτ hτK a' (alt_of_isAltOrHerm hB' hσ) x y)
    · exact H.exists_equiv_herm hτ hτid H'
        (fun x y => hfun_herm τ hτ hτK a (herm_of_isAltOrHerm hB hσ) x y)
        (fun x y => hfun_herm τ hτ hτK a' (herm_of_isAltOrHerm hB' hσ) x y)

/-- Equal `K`-dimension and a `K`-algebra isomorphism `F₁ ≃ F₂` give a `ψ`-semilinear `K`-linear
isomorphism `W₁ ≃ W₂` (compare `F`-bases; the `F`-dimension is `dim_K W / dim_K F`). -/
theorem exists_semilinear_equiv {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra K F₁] [Algebra K F₂]
    [Module.Finite K F₁] [Module.Finite K F₂]
    {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁] [Module.Finite K W₁]
    [AddCommGroup W₂] [Module K W₂] [Module.Finite K W₂]
    (ρ₁ : F₁ →ₐ[K] Module.End K W₁) (ρ₂ : F₂ →ₐ[K] Module.End K W₂) (ψ : F₁ ≃ₐ[K] F₂)
    (hdim : Module.finrank K W₁ = Module.finrank K W₂) :
    ∃ φ : W₁ ≃ₗ[K] W₂, ∀ c x, φ (ρ₁ c x) = ρ₂ (ψ c) (φ x) := by
  classical
  letI i1 : Module F₁ W₁ := Module.compHom W₁ (ρ₁ : F₁ →+* Module.End K W₁)
  letI i2 : Module F₁ W₂ := Module.compHom W₂ ((ρ₂ : F₂ →+* Module.End K W₂).comp (ψ : F₁ →+* F₂))
  haveI s1 : IsScalarTower K F₁ W₁ := ⟨fun a c x => by
    show ρ₁ ((a • c)) x = a • ρ₁ c x
    rw [map_smul]; rfl⟩
  haveI s2 : IsScalarTower K F₁ W₂ := ⟨fun a c x => by
    show ρ₂ (ψ (a • c)) x = a • ρ₂ (ψ c) x
    rw [map_smul, map_smul]; rfl⟩
  haveI : Module.Finite F₁ W₁ := Module.Finite.of_restrictScalars_finite K F₁ W₁
  haveI : Module.Finite F₁ W₂ := Module.Finite.of_restrictScalars_finite K F₁ W₂
  have hF : 0 < Module.finrank K F₁ := Module.finrank_pos
  have h1 := Module.finrank_mul_finrank K F₁ W₁
  have h2 := Module.finrank_mul_finrank K F₁ W₂
  have hfin : Module.finrank F₁ W₁ = Module.finrank F₁ W₂ := by
    apply Nat.eq_of_mul_eq_mul_left hF
    rw [h1, h2, hdim]
  let e : W₁ ≃ₗ[F₁] W₂ := LinearEquiv.ofFinrankEq W₁ W₂ hfin
  refine ⟨e.restrictScalars K, fun c x => ?_⟩
  have := e.map_smul c x
  exact this

/-- **Two pieces with a field action are isometric** (semilinearly, along `ψ`). -/
theorem exists_isom_semilinear {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra K F₁] [Algebra K F₂]
    [Module.Finite K F₁] [Module.Finite K F₂]
    {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁] [Module.Finite K W₁]
    [AddCommGroup W₂] [Module K W₂] [Module.Finite K W₂]
    (ρ₁ : F₁ →ₐ[K] Module.End K W₁) (ρ₂ : F₂ →ₐ[K] Module.End K W₂)
    (τ₁ : F₁ →+* F₁) (τ₂ : F₂ →+* F₂) (hτ₁ : ∀ c, τ₁ (τ₁ c) = c) (hτ₂ : ∀ c, τ₂ (τ₂ c) = c)
    (hτK₁ : ∀ a : K, τ₁ (algebraMap K F₁ a) = algebraMap K F₁ (σ a))
    (B₁ : W₁ →ₗ[K] W₁ →ₛₗ[σ] K) (B₂ : W₂ →ₗ[K] W₂ →ₛₗ[σ] K)
    (hB₁ : IsAltOrHermOn σ B₁) (hB₂ : IsAltOrHermOn σ B₂)
    (hn₁ : B₁.Nondegenerate) (hn₂ : B₂.Nondegenerate)
    (a₁ : ∀ c x y, B₁ (ρ₁ c x) y = B₁ x (ρ₁ (τ₁ c) y))
    (a₂ : ∀ c x y, B₂ (ρ₂ c x) y = B₂ x (ρ₂ (τ₂ c) y))
    (ψ : F₁ ≃ₐ[K] F₂) (hψ : ∀ c, ψ (τ₁ c) = τ₂ (ψ c))
    (hdim : Module.finrank K W₁ = Module.finrank K W₂) :
    ∃ g : W₁ ≃ₗ[K] W₂, (∀ c x, g (ρ₁ c x) = ρ₂ (ψ c) (g x)) ∧
      ∀ x y, B₂ (g x) (g y) = B₁ x y := by
  obtain ⟨φ, hφ⟩ := exists_semilinear_equiv ρ₁ ρ₂ ψ hdim
  let B₂' : W₁ →ₗ[K] W₁ →ₛₗ[σ] K :=
    LinearMap.mk₂'ₛₗ (RingHom.id K) σ (fun x y => B₂ (φ x) (φ y))
      (fun x x' y => by simp) (fun c x y => by simp) (fun x y y' => by simp)
      (fun c x y => by simp)
  have hB₂' : ∀ x y, B₂' x y = B₂ (φ x) (φ y) := fun x y => rfl
  have hn₂' : B₂'.Nondegenerate := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · apply φ.injective
      rw [map_zero]
      refine hn₂.1 _ fun w => ?_
      have := hx (φ.symm w)
      rwa [hB₂', LinearEquiv.apply_symm_apply] at this
    · apply φ.injective
      rw [map_zero]
      refine hn₂.2 _ fun w => ?_
      have := hy (φ.symm w)
      rwa [hB₂', LinearEquiv.apply_symm_apply] at this
  have hAH : IsAltOrHermOn σ B₂' := by
    rcases hB₂ with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, fun u => h2 _⟩
    · exact Or.inr ⟨h1, h2, fun u v => h3 _ _⟩
  have ha₂' : ∀ c x y, B₂' (ρ₁ c x) y = B₂' x (ρ₁ (τ₁ c) y) := by
    intro c x y
    rw [hB₂', hB₂', hφ, hφ, a₂, hψ]
  obtain ⟨g, hg1, hg2⟩ := exists_fieldLinear_isom_of_forms ρ₁ τ₁ hτ₁ hτK₁ B₁ B₂' hB₁ hAH hn₁ hn₂'
    a₁ ha₂'
  refine ⟨g.symm.trans φ, fun c x => ?_, fun x y => ?_⟩
  · simp only [LinearEquiv.trans_apply]
    have : g.symm (ρ₁ c x) = ρ₁ c (g.symm x) := by
      apply g.injective
      rw [hg1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [this, hφ]
  · simp only [LinearEquiv.trans_apply]
    rw [← hB₂', hg2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-! ### Variants for `τ ≠ id` and a symmetric `σ`-form -/

/-- **Single-field classification.**  Two nondegenerate alternating/hermitian forms on the same
`F`-space `W`, both having the adjoint involution `τ` on `F`, differ by an `F`-linear
automorphism of `W`.  (Via the trace forms `h` with `Tr (c * h x y) = B (c • x) y`, which are
alternating (`τ = id`), `τ`-hermitian, or skew-hermitian (`σ = id`, `τ ≠ id`; multiply by
`δ = a - τ a`).) -/
theorem exists_fieldLinear_isom_of_forms_ne {F : Type} [Field F] [Algebra K F] [Module.Finite K F]
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : F →ₐ[K] Module.End K W) (τ : F →+* F) (hτ : ∀ c, τ (τ c) = c)
    (hτK : ∀ a : K, τ (algebraMap K F a) = algebraMap K F (σ a))
    (B B' : W →ₗ[K] W →ₛₗ[σ] K) (hτid : τ ≠ RingHom.id F)
    (hh : ∀ u v, B v u = σ (B u v)) (hh' : ∀ u v, B' v u = σ (B' u v))
    (hn : B.Nondegenerate) (hn' : B'.Nondegenerate)
    (a : ∀ c x y, B (ρ c x) y = B x (ρ (τ c) y))
    (a' : ∀ c x y, B' (ρ c x) y = B' x (ρ (τ c) y)) :
    ∃ g : W ≃ₗ[K] W, (∀ c x, g (ρ c x) = ρ c (g x)) ∧ ∀ x y, B' x y = B (g x) (g y) := by
  haveI : Finite F := Module.finite_of_finite K
  haveI : FiniteDimensional F (RandomGeneration.FieldExtForms.Tw ρ) :=
    Module.Finite.of_restrictScalars_finite K F _
  have H := hfun_isNdSesq τ hτ hn a
  have H' := hfun_isNdSesq τ hτ hn' a'
  suffices key : ∃ g : RandomGeneration.FieldExtForms.Tw ρ ≃ₗ[F] RandomGeneration.FieldExtForms.Tw ρ,
      ∀ x y : RandomGeneration.FieldExtForms.Tw ρ, hfun ρ B' x y = hfun ρ B (g x) (g y) by
    obtain ⟨g, hg⟩ := key
    refine ⟨g.restrictScalars K, fun c x => g.map_smul c x, fun x y => ?_⟩
    rw [← trace_hfun_one (ρ := ρ) (B := B') x y, hg x y]
    exact trace_hfun_one (ρ := ρ) (B := B) (g x) (g y)
  exact H.exists_equiv_herm hτ hτid H'
    (fun x y => hfun_herm τ hτ hτK a hh x y)
    (fun x y => hfun_herm τ hτ hτK a' hh' x y)

/-- **Two pieces with a field action are isometric** (semilinearly, along `ψ`). -/
theorem exists_isom_semilinear_ne {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra K F₁] [Algebra K F₂]
    [Module.Finite K F₁] [Module.Finite K F₂]
    {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁] [Module.Finite K W₁]
    [AddCommGroup W₂] [Module K W₂] [Module.Finite K W₂]
    (ρ₁ : F₁ →ₐ[K] Module.End K W₁) (ρ₂ : F₂ →ₐ[K] Module.End K W₂)
    (τ₁ : F₁ →+* F₁) (τ₂ : F₂ →+* F₂) (hτ₁ : ∀ c, τ₁ (τ₁ c) = c) (hτ₂ : ∀ c, τ₂ (τ₂ c) = c)
    (hτK₁ : ∀ a : K, τ₁ (algebraMap K F₁ a) = algebraMap K F₁ (σ a))
    (B₁ : W₁ →ₗ[K] W₁ →ₛₗ[σ] K) (B₂ : W₂ →ₗ[K] W₂ →ₛₗ[σ] K)
    (hτid : τ₁ ≠ RingHom.id F₁)
    (hh₁ : ∀ u v, B₁ v u = σ (B₁ u v)) (hh₂ : ∀ u v, B₂ v u = σ (B₂ u v))
    (hn₁ : B₁.Nondegenerate) (hn₂ : B₂.Nondegenerate)
    (a₁ : ∀ c x y, B₁ (ρ₁ c x) y = B₁ x (ρ₁ (τ₁ c) y))
    (a₂ : ∀ c x y, B₂ (ρ₂ c x) y = B₂ x (ρ₂ (τ₂ c) y))
    (ψ : F₁ ≃ₐ[K] F₂) (hψ : ∀ c, ψ (τ₁ c) = τ₂ (ψ c))
    (hdim : Module.finrank K W₁ = Module.finrank K W₂) :
    ∃ g : W₁ ≃ₗ[K] W₂, (∀ c x, g (ρ₁ c x) = ρ₂ (ψ c) (g x)) ∧
      ∀ x y, B₂ (g x) (g y) = B₁ x y := by
  obtain ⟨φ, hφ⟩ := exists_semilinear_equiv ρ₁ ρ₂ ψ hdim
  let B₂' : W₁ →ₗ[K] W₁ →ₛₗ[σ] K :=
    LinearMap.mk₂'ₛₗ (RingHom.id K) σ (fun x y => B₂ (φ x) (φ y))
      (fun x x' y => by simp) (fun c x y => by simp) (fun x y y' => by simp)
      (fun c x y => by simp)
  have hB₂' : ∀ x y, B₂' x y = B₂ (φ x) (φ y) := fun x y => rfl
  have hn₂' : B₂'.Nondegenerate := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · apply φ.injective
      rw [map_zero]
      refine hn₂.1 _ fun w => ?_
      have := hx (φ.symm w)
      rwa [hB₂', LinearEquiv.apply_symm_apply] at this
    · apply φ.injective
      rw [map_zero]
      refine hn₂.2 _ fun w => ?_
      have := hy (φ.symm w)
      rwa [hB₂', LinearEquiv.apply_symm_apply] at this
  have hAH : ∀ u v, B₂' v u = σ (B₂' u v) := fun u v => hh₂ _ _
  have ha₂' : ∀ c x y, B₂' (ρ₁ c x) y = B₂' x (ρ₁ (τ₁ c) y) := by
    intro c x y
    rw [hB₂', hB₂', hφ, hφ, a₂, hψ]
  obtain ⟨g, hg1, hg2⟩ := exists_fieldLinear_isom_of_forms_ne ρ₁ τ₁ hτ₁ hτK₁ B₁ B₂' hτid hh₁ hAH hn₁ hn₂'
    a₁ ha₂'
  refine ⟨g.symm.trans φ, fun c x => ?_, fun x y => ?_⟩
  · simp only [LinearEquiv.trans_apply]
    have : g.symm (ρ₁ c x) = ρ₁ c (g.symm x) := by
      apply g.injective
      rw [hg1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [this, hφ]
  · simp only [LinearEquiv.trans_apply]
    rw [← hB₂', hg2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end NikolovSegal.MS.Forms
