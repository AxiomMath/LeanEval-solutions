module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.Twisted

/-!
# O2b: quadratic forms in characteristic 2 and field structures

BLUEPRINT-MSForms.md §3, node O2b, quadratic version in characteristic 2.  For a quadratic
form `Q` over a finite field `K` of characteristic 2 with nondegenerate polar form, and a
self-adjoint `E`-structure `ρ` (`E/K` finite), `Q = Tr_{E/K} ∘ q` for a unique `E`-quadratic form
`q` with `Q (ρ x v) = Tr (x² q v)`.  This gives the classification of such structures up to
`Q`-isometry (`qconj_char_two`): the polar form of `q` is the hermitian-type form `Bl`, and
nondegenerate quadratic forms over `E` of given dimension form at most two classes
(`FormsWitt.quadratic_two_classes`; Witt).

## Main definitions
* `fsqrt`: square root in a finite field of characteristic 2 (inverse of Frobenius).
* `qfun`, `qform`: the `E`-valued quadratic function and the resulting `E`-quadratic form on `Tw ρ`.
* `QConj Q ρ' ρ`: a `Q`-isometry intertwining `ρ'` with `ρ`.

## Main results
* `fsqrt_add`, `fsqrt_mul`: `fsqrt` is a ring homomorphism.
* `exists_linear_sq`: an additive Frobenius-semilinear functional is the square of a linear one.
* `polarBilin_qform`: the polar form of `qform` is `Bl hρ`.
* `qconj_of_quadEquiv`, `qconj_char_two`: among three self-adjoint `E`-structures two are
  `Q`-conjugate.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.Twisted

open RandomGeneration RandomGeneration.FieldExtForms

/-! ### Square roots in characteristic 2 -/

section Sqrt

variable {F : Type*} [Field F] [Finite F]

/-- In characteristic 2, squaring is injective: `r * r = s * s` implies `r = s`. -/
theorem eq_of_mul_self_eq (h2 : (2 : F) = 0) {r s : F} (h : r * r = s * s) : r = s := by
  have : (r - s) * (r - s) = 0 := by linear_combination h + (s * s - r * s) * h2
  exact sub_eq_zero.1 (mul_self_eq_zero.1 this)

/-- Square root in a finite field of characteristic 2 (inverse of the Frobenius `x ↦ x * x`). -/
noncomputable def fsqrt (h2 : (2 : F) = 0) (a : F) : F :=
  Classical.choose (FormsWitt.Sym.exists_mul_self h2 a)

/-- `fsqrt a` is a square root of `a`: `fsqrt a * fsqrt a = a`. -/
theorem fsqrt_spec (h2 : (2 : F) = 0) (a : F) : fsqrt h2 a * fsqrt h2 a = a :=
  Classical.choose_spec (FormsWitt.Sym.exists_mul_self h2 a)

/-- `fsqrt (r * r) = r`. -/
theorem fsqrt_self_mul (h2 : (2 : F) = 0) (r : F) : fsqrt h2 (r * r) = r :=
  eq_of_mul_self_eq h2 (fsqrt_spec h2 _)

/-- `fsqrt` is additive. -/
theorem fsqrt_add (h2 : (2 : F) = 0) (a b : F) : fsqrt h2 (a + b) = fsqrt h2 a + fsqrt h2 b := by
  apply eq_of_mul_self_eq h2
  have ha := fsqrt_spec h2 a
  have hb := fsqrt_spec h2 b
  have hab := fsqrt_spec h2 (a + b)
  linear_combination hab - ha - hb - (fsqrt h2 a * fsqrt h2 b) * h2

/-- `fsqrt` is multiplicative. -/
theorem fsqrt_mul (h2 : (2 : F) = 0) (a b : F) : fsqrt h2 (a * b) = fsqrt h2 a * fsqrt h2 b := by
  apply eq_of_mul_self_eq h2
  have ha := fsqrt_spec h2 a
  have hb := fsqrt_spec h2 b
  have hab := fsqrt_spec h2 (a * b)
  linear_combination hab - (fsqrt h2 b * fsqrt h2 b) * ha - a * hb

end Sqrt

section KE

variable {K : Type*} [Field K] [Finite K] {E : Type*} [Field E] [Algebra K E] [Finite E]

/-- If `2 = 0` in `K`, then `2 = 0` in any `K`-algebra `E`. -/
theorem two_eq_zero_of_algebra (h2 : (2 : K) = 0) : (2 : E) = 0 := by
  have : algebraMap K E 2 = 0 := by rw [h2, map_zero]
  rwa [map_ofNat] at this

/-- `fsqrt` commutes with the structure map `K → E`. -/
theorem fsqrt_algebraMap (h2 : (2 : K) = 0) (a : K) :
    fsqrt (two_eq_zero_of_algebra (E := E) h2) (algebraMap K E a) =
      algebraMap K E (fsqrt h2 a) := by
  apply eq_of_mul_self_eq (two_eq_zero_of_algebra h2)
  rw [fsqrt_spec, ← map_mul, fsqrt_spec]

/-- Additive Frobenius-semilinear functionals in characteristic 2 are squares of linear ones. -/
theorem exists_linear_sq (h2 : (2 : K) = 0) {M : Type*} [AddCommGroup M] [Module K M]
    (D : M → K) (hadd : ∀ u v, D (u + v) = D u + D v)
    (hsm : ∀ (c : K) u, D (c • u) = c * c * D u) : ∃ φ : M →ₗ[K] K, ∀ u, D u = φ u * φ u :=
  ⟨{ toFun := fun u => fsqrt h2 (D u)
     map_add' := fun u v => by simp only [hadd, fsqrt_add]
     map_smul' := fun c u => by
       show fsqrt h2 (D (c • u)) = c * fsqrt h2 (D u)
       rw [hsm, fsqrt_mul, fsqrt_self_mul] },
    fun u => (fsqrt_spec h2 _).symm⟩

end KE

section QuadChar2

variable {K : Type*} [Field K] [Finite K] {E : Type*} [Field E] [Algebra K E] [Finite E]
  {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
  {ρ : E →ₐ[K] Module.End K V}

/-- In characteristic 2 the polar form of a quadratic form is alternating: `polarBilin Q x x = 0`. -/
theorem polar_self_eq_zero (h2 : (2 : K) = 0) (x : V) : QuadraticMap.polarBilin Q x x = 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul, ← two_mul, h2,
    zero_mul]

variable (h2 : (2 : K) = 0) (hρ : SelfAdj (QuadraticMap.polarBilin Q) ρ)
include h2 hρ

/-- For a self-adjoint `E`-structure `ρ` in characteristic 2, `polarBilin Q (ρ z u) u = 0`. -/
theorem polar_rho_self (z : E) (u : V) : QuadraticMap.polarBilin Q (ρ z u) u = 0 := by
  have hz : z = fsqrt (two_eq_zero_of_algebra h2) z * fsqrt (two_eq_zero_of_algebra h2) z :=
    (fsqrt_spec _ z).symm
  rw [hz, map_mul, Module.End.mul_apply, hρ _ (ρ _ u) u]
  exact polar_self_eq_zero h2 _

/-- `x ↦ Q (ρ x u)` is additive in characteristic 2 (self-adjointness kills the cross term). -/
theorem lam_add (u : V) (x y : E) : Q (ρ (x + y) u) = Q (ρ x u) + Q (ρ y u) := by
  rw [map_add, LinearMap.add_apply, QuadraticMap.map_add (⇑Q)]
  have := polar_rho_self h2 hρ (y * x) u
  rw [map_mul, Module.End.mul_apply, hρ y, QuadraticMap.polarBilin_apply_apply] at this
  rw [this, add_zero]

/-- `Q (ρ (a • x) u) = a² · Q (ρ x u)` for `a ∈ K`. -/
theorem lam_smul (u : V) (a : K) (x : E) : Q (ρ (a • x) u) = a * a * Q (ρ x u) := by
  rw [map_smul, LinearMap.smul_apply, QuadraticMap.map_smul, smul_eq_mul]

/-- Trace-duality: there is `c ∈ E` with `Tr (y * c) = Q (ρ (fsqrt y) u)` for all `y`. -/
theorem exists_qdual (u : V) :
    ∃ c : E, ∀ y, Algebra.trace K E (y * c) =
      Q (ρ (fsqrt (two_eq_zero_of_algebra h2) y) u) := by
  refine exists_dual
    { toFun := fun y => Q (ρ (fsqrt (two_eq_zero_of_algebra h2) y) u)
      map_add' := fun y y' => by
        simp only [fsqrt_add, lam_add h2 hρ]
      map_smul' := fun a y => by
        show Q (ρ (fsqrt (two_eq_zero_of_algebra h2) (a • y)) u) = a * _
        rw [Algebra.smul_def, fsqrt_mul, fsqrt_algebraMap h2, ← Algebra.smul_def, lam_smul h2 hρ,
          fsqrt_spec] }

/-- The `E`-valued quadratic form: `Q (ρ x v) = Tr (x² q v)`. -/
noncomputable def qfun (u : V) : E := Classical.choose (exists_qdual h2 hρ u)

/-- Defining property of `qfun`: `Tr (y * qfun u) = Q (ρ (fsqrt y) u)`. -/
theorem qfun_spec (u : V) (y : E) : Algebra.trace K E (y * qfun h2 hρ u) =
    Q (ρ (fsqrt (two_eq_zero_of_algebra h2) y) u) :=
  Classical.choose_spec (exists_qdual h2 hρ u) y

/-- `qfun (ρ a u) = a² * qfun u`. -/
theorem qfun_smul (a : E) (u : V) : qfun h2 hρ (ρ a u) = a * a * qfun h2 hρ u := by
  refine eq_of_trace_eq (K := K) (L := E) fun y => ?_
  have e : y * (a * a * qfun h2 hρ u) = (y * (a * a)) * qfun h2 hρ u := by ring
  rw [e, qfun_spec, qfun_spec, fsqrt_mul, fsqrt_self_mul, map_mul, Module.End.mul_apply]

/-- `qfun (u + v) = qfun u + qfun v + lform B ρ u v`, the polar term being the transfer form of `B`. -/
theorem qfun_add (u v : V) :
    qfun h2 hρ (u + v) = qfun h2 hρ u + qfun h2 hρ v + lform (QuadraticMap.polarBilin Q) ρ u v := by
  refine eq_of_trace_eq (K := K) (L := E) fun y => ?_
  obtain ⟨s, hs⟩ : ∃ s, y = s * s := ⟨_, (fsqrt_spec (two_eq_zero_of_algebra h2) y).symm⟩
  subst hs
  rw [mul_add, mul_add, map_add, map_add, qfun_spec, qfun_spec, qfun_spec, lform_spec,
    fsqrt_self_mul, map_add, QuadraticMap.map_add (⇑Q), map_mul, Module.End.mul_apply, hρ s,
    QuadraticMap.polarBilin_apply_apply]

/-- `Tr_{E/K} (qfun u) = Q u`. -/
theorem qfun_one (u : V) : Algebra.trace K E (qfun h2 hρ u) = Q u := by
  have := qfun_spec h2 hρ u 1
  have h1 : fsqrt (two_eq_zero_of_algebra (E := E) h2) 1 = 1 :=
    by simpa using fsqrt_self_mul (F := E) (two_eq_zero_of_algebra (E := E) h2) 1
  rw [h1, map_one, Module.End.one_apply, one_mul] at this
  exact this

/-- The `E`-quadratic form on `Tw ρ` with `Q = Tr ∘ q`. -/
noncomputable def qform : QuadraticForm E (Tw ρ) where
  toFun u := qfun h2 hρ (show V from u)
  toFun_smul a u := by
    show qfun h2 hρ (ρ a (show V from u)) = (a * a) • qfun h2 hρ (show V from u)
    rw [qfun_smul, smul_eq_mul]
  exists_companion' := ⟨Bl hρ, fun u v => qfun_add h2 hρ (show V from u) (show V from v)⟩

/-- The polar bilinear form of `qform` is the transfer form `Bl hρ`. -/
theorem polarBilin_qform : QuadraticMap.polarBilin (qform h2 hρ) = Bl hρ := by
  apply LinearMap.ext₂
  intro u v
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  have h := qfun_add h2 hρ (show V from u) (show V from v)
  show qfun h2 hρ ((show V from u) + (show V from v)) - qfun h2 hρ (show V from u) -
    qfun h2 hρ (show V from v) = lform _ ρ (show V from u) (show V from v)
  rw [h]; abel

end QuadChar2

section Classify

variable {K : Type*} [Field K] [Finite K] {E : Type*} [Field E] [Algebra K E] [Finite E]
  {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- A `Q`-isometry commuting with the `E`-actions (`g ∘ ρ' x = ρ x ∘ g`). -/
def QConj (Q : QuadraticForm K V) (ρ' ρ : E →ₐ[K] Module.End K V) : Prop :=
  ∃ g : V ≃ₗ[K] V, (∀ u, Q (g u) = Q u) ∧ ∀ x v, g (ρ' x v) = ρ x (g v)

/-- General fact: the polar bilinear form of a quadratic form is symmetric. -/
theorem polarBilin_isSymm (Q : QuadraticForm K V) :
    LinearMap.BilinForm.IsSymm (QuadraticMap.polarBilin Q) :=
  ⟨fun x y => by simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q x y]⟩

/-- General fact: pulling back a nondegenerate bilinear form along a linear equivalence preserves
nondegeneracy. -/
theorem nondeg_compl_equiv {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {B : LinearMap.BilinForm F N} (hB : B.Nondegenerate)
    (e : M ≃ₗ[F] N) : (B.compl₁₂ (e : M →ₗ[F] N) (e : M →ₗ[F] N)).Nondegenerate := by
  have := LinearMap.Nondegenerate.congr e.symm e.symm hB
  convert this using 1
  ext x y
  simp

variable (h2 : (2 : K) = 0)

/-- If `W` is an `E`-space with `E`-isomorphisms `e : W ≃ Tw ρ`, `e' : W ≃ Tw ρ'` and an
`E`-automorphism `g` of `W` carrying the pulled-back `qform ρ'` to the pulled-back `qform ρ`, then
`ρ'` and `ρ` are `Q`-conjugate. -/
theorem qconj_of_quadEquiv {ρ ρ' : E →ₐ[K] Module.End K V}
    (hρ : SelfAdj (QuadraticMap.polarBilin Q) ρ) (hρ' : SelfAdj (QuadraticMap.polarBilin Q) ρ')
    {W : Type*} [AddCommGroup W] [Module E W] (e : W ≃ₗ[E] Tw ρ) (e' : W ≃ₗ[E] Tw ρ')
    (g : W ≃ₗ[E] W)
    (hg : ∀ x, (qform h2 hρ').comp (e' : W →ₗ[E] Tw ρ') x =
      (qform h2 hρ).comp (e : W →ₗ[E] Tw ρ) (g x)) : QConj Q ρ' ρ := by
  let F : Tw ρ' ≃ₗ[E] Tw ρ := e'.symm.trans (g.trans e)
  have hF : ∀ u : Tw ρ', qform h2 hρ (F u) = qform h2 hρ' u := by
    intro u
    have := hg (e'.symm u)
    simpa [F] using this.symm
  refine ⟨F.restrictScalars K, fun u => ?_, fun x v => F.map_smul x v⟩
  show Q (show V from F u) = Q u
  rw [← qfun_one h2 hρ (show V from F u), ← qfun_one h2 hρ' u]
  exact congrArg (Algebra.trace K E) (hF u)

/-- Characteristic 2: among three self-adjoint `E`-structures on a nondegenerate quadratic space,
two are conjugate by a `Q`-isometry. -/
theorem qconj_char_two [Module.Finite K V] (h2 : (2 : K) = 0)
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) {ρ₁ ρ₂ ρ₃ : E →ₐ[K] Module.End K V}
    (h₁ : SelfAdj (QuadraticMap.polarBilin Q) ρ₁) (h₂' : SelfAdj (QuadraticMap.polarBilin Q) ρ₂)
    (h₃ : SelfAdj (QuadraticMap.polarBilin Q) ρ₃) :
    QConj Q ρ₂ ρ₁ ∨ QConj Q ρ₃ ρ₁ ∨ QConj Q ρ₃ ρ₂ := by
  haveI : FiniteDimensional K E := inferInstance
  haveI : FiniteDimensional E (Tw ρ₁) := Module.Finite.of_restrictScalars_finite K E (Tw ρ₁)
  obtain ⟨e₂⟩ := nonempty_tw_equiv ρ₂ ρ₁
  obtain ⟨e₃⟩ := nonempty_tw_equiv ρ₃ ρ₁
  let e₁ : Tw ρ₁ ≃ₗ[E] Tw ρ₁ := LinearEquiv.refl E _
  have hs := polarBilin_isSymm Q
  have hn : ∀ {ρ : E →ₐ[K] Module.End K V} (hρ : SelfAdj (QuadraticMap.polarBilin Q) ρ)
      (e : Tw ρ₁ ≃ₗ[E] Tw ρ), (QuadraticMap.polarBilin
        ((qform h2 hρ).comp (e : Tw ρ₁ →ₗ[E] Tw ρ))).Nondegenerate := by
    intro ρ hρ e
    rw [QuadraticMap.polarBilin_comp, polarBilin_qform]
    exact nondeg_compl_equiv (Bl_nondeg hρ hnd hs) e
  rcases FormsWitt.quadratic_two_classes (hn h₁ e₁) (hn h₂' e₂) (hn h₃ e₃) with h | h | h
  · obtain ⟨g, hg⟩ := h
    exact Or.inl (qconj_of_quadEquiv h2 h₁ h₂' e₁ e₂ g hg)
  · obtain ⟨g, hg⟩ := h
    exact Or.inr (Or.inl (qconj_of_quadEquiv h2 h₁ h₃ e₁ e₃ g hg))
  · obtain ⟨g, hg⟩ := h
    exact Or.inr (Or.inr (qconj_of_quadEquiv h2 h₂' h₃ e₂ e₃ g hg))

end Classify

end NikolovSegal.MS.Forms.Twisted
