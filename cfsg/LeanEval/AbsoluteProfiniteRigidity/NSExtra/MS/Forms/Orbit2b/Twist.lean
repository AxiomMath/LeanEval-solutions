module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FieldExtForms

/-!
# O2b: the `E`-valued form attached to a field of adjointable endomorphisms (twisted transfer)

BLUEPRINT-MSForms.md §3, node O2b ("`B = Tr ∘ h` for a `Z`-hermitian / bilinear `h`
(transfer)").  Let `K` be a finite field, `E/K` a finite field extension, `V` a `K`-space with a
`σ`-sesquilinear form `B`, and `ρ : E →ₐ[K] End_K V` an embedding such that `ρ x` has the adjoint
`ρ (τ x)` for an involutive ring automorphism `τ` of `E`.  Then `B = Tr_{E/K} ∘ h` for a unique
`h : V × V → E` which is `E`-linear in the first and `τ`-semilinear in the second variable
(the "transfer" / Frobenius-reciprocity step; it uses non-degeneracy of the trace form
`(x, y) ↦ Tr_{E/K}(x y)`, Lidl–Niederreiter, *Finite Fields*, Ch. 2 §3).  This generalises
`FieldExtForms.lform` (where `τ = id`).

## Main definitions
* `twForm B ρ`: the `E`-valued form with `Tr (x * twForm v w) = B (ρ x v) w`.
* `twBl`: `twForm` as a `τ`-sesquilinear `E`-form on `Tw ρ` (`V` as an `E`-space).
* `NondegForm`, `scaleForm`: non-degenerate `τ`-sesquilinear forms and scaling by `θ`.

## Main results
* `trace_twBl`: `Tr_{E/K} ∘ twBl = B`.
* `twist_equiv_same`, `twist_equiv`: classification of non-degenerate alternating / (scaled)
  hermitian `τ`-forms over a finite field `E` by dimension alone (Witt / classification of hermitian
  and alternating forms over finite fields).
* `exists_twist_conj`: two `τ`-adjoint embeddings of `E` are conjugate by an isometry of `B`.
* `ringEquiv_eq_of_sq_eq_one`, `exists_algEquiv_comm`: uniqueness of the involution of a finite
  field and the intertwining isomorphism between two fields with simultaneously trivial / nontrivial
  involutions.
* `exists_twist_conj_pair`: pairwise conjugacy of two field centres of the same degree.

Literature: Aschbacher, Invent. Math. 76 (1984); Kleidman–Liebeck, Ch. 4 (the field-extension
family `𝒞₃`); Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv 1102.3037); Witt's theorem.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open RandomGeneration RandomGeneration.FieldExtForms

section Twist

variable {K : Type*} [Field K] [Finite K] {E : Type*} [Field E] [Finite E] [Algebra K E]
  {V : Type*} [AddCommGroup V] [Module K V] {σ : K →+* K}
  (B : V →ₗ[K] V →ₛₗ[σ] K) (ρ : E →ₐ[K] Module.End K V)

/-- The linear functional `x ↦ B(ρ x v, w)`. -/
def twFnl (v w : V) : E →ₗ[K] K where
  toFun x := B (ρ x v) w
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

/-- The `E`-valued form whose trace (twisted by `ρ`) is `B`. -/
noncomputable def twForm (v w : V) : E := Classical.choose (exists_dual (twFnl B ρ v w))

/-- Defining property of the transfer form: `Tr_{E/K} (x * twForm B ρ v w) = B (ρ x v) w`. -/
theorem twForm_spec (v w : V) (x : E) :
    Algebra.trace K E (x * twForm B ρ v w) = B (ρ x v) w :=
  Classical.choose_spec (exists_dual (twFnl B ρ v w)) x

/-- `twForm B ρ v w` is the unique `c` with `Tr (x * c) = B (ρ x v) w` for all `x`. -/
theorem twForm_eq {v w : V} {c : E} (h : ∀ x, Algebra.trace K E (x * c) = B (ρ x v) w) :
    twForm B ρ v w = c :=
  eq_of_trace_eq fun x => by rw [twForm_spec, h]

variable {B ρ}

/-- `twForm` is additive in the first variable. -/
theorem twForm_add_left (v v' w : V) :
    twForm B ρ (v + v') w = twForm B ρ v w + twForm B ρ v' w :=
  twForm_eq B ρ fun x => by
    rw [mul_add, map_add, twForm_spec, twForm_spec, map_add, map_add, LinearMap.add_apply]

/-- `twForm` is additive in the second variable. -/
theorem twForm_add_right (v w w' : V) :
    twForm B ρ v (w + w') = twForm B ρ v w + twForm B ρ v w' :=
  twForm_eq B ρ fun x => by rw [mul_add, map_add, twForm_spec, twForm_spec, map_add]

/-- `twForm` is `E`-linear in the first variable: `twForm (ρ a v) w = a * twForm v w`. -/
theorem twForm_smul_left (a : E) (v w : V) : twForm B ρ (ρ a v) w = a * twForm B ρ v w :=
  twForm_eq B ρ fun x => by
    rw [← mul_assoc, twForm_spec]
    simp [map_mul]

/-- `twForm` is `τ`-semilinear in the second variable, given the adjointness `B (ρ x v) w = B v (ρ (τ
x) w)`. -/
theorem twForm_smul_right (τ : E ≃+* E) (hτ2 : ∀ x, τ (τ x) = x)
    (hadj : ∀ x v w, B (ρ x v) w = B v (ρ (τ x) w)) (a : E) (v w : V) :
    twForm B ρ v (ρ a w) = τ a * twForm B ρ v w :=
  twForm_eq B ρ fun x => by
    rw [← mul_assoc, twForm_spec, mul_comm x, map_mul]
    exact (by rw [hadj (τ a) (ρ x v) w, hτ2] : B ((ρ (τ a)) ((ρ x) v)) w = _)

variable (τ : E ≃+* E) (hτ2 : ∀ x, τ (τ x) = x)
  (hadj : ∀ x v w, B (ρ x v) w = B v (ρ (τ x) w))

include hτ2 hadj in
/-- The `τ`-sesquilinear `E`-form on `Tw ρ` whose trace is `B`. -/
noncomputable def twBl : Tw ρ →ₗ[E] Tw ρ →ₛₗ[(τ : E →+* E)] E :=
  LinearMap.mk₂'ₛₗ (RingHom.id E) (τ : E →+* E)
    (fun v w : Tw ρ => twForm B ρ (show V from v) (show V from w))
    (fun v v' w => twForm_add_left (show V from v) (show V from v') (show V from w))
    (fun a v w => twForm_smul_left a (show V from v) (show V from w))
    (fun v w w' => twForm_add_right (show V from v) (show V from w) (show V from w'))
    (fun a v w => twForm_smul_right τ hτ2 hadj a (show V from v) (show V from w))

/-- `twBl` is `twForm` on the underlying vectors. -/
theorem twBl_apply (v w : Tw ρ) :
    twBl τ hτ2 hadj v w = twForm B ρ (show V from v) (show V from w) := rfl

/-- The transfer is a section of the trace: `Tr_{E/K} (twBl v w) = B v w`. -/
theorem trace_twBl (v w : Tw ρ) : Algebra.trace K E (twBl τ hτ2 hadj v w) = B v w := by
  have := twForm_spec B ρ (show V from v) (show V from w) 1
  rw [map_one, Module.End.one_apply, one_mul] at this
  rw [twBl_apply]; exact this

end Twist

section Classify

variable {E : Type*} [Field E] [Finite E] (τ : E ≃+* E)
  {W : Type*} [AddCommGroup W] [Module E W]

/-- Scaling a `τ`-sesquilinear form by `θ`. -/
def scaleForm (θ : E) (b : W →ₗ[E] W →ₛₗ[(τ : E →+* E)] E) :
    W →ₗ[E] W →ₛₗ[(τ : E →+* E)] E :=
  LinearMap.mk₂'ₛₗ (RingHom.id E) (τ : E →+* E) (fun x y => θ * b x y)
    (fun x x' y => by rw [map_add, LinearMap.add_apply, mul_add])
    (fun c x y => by simp [mul_left_comm])
    (fun x y y' => by rw [map_add, mul_add])
    (fun c x y => by simp [mul_left_comm])

/-- `scaleForm τ θ b x y = θ * b x y`. -/
theorem scaleForm_apply (θ : E) (b : W →ₗ[E] W →ₛₗ[(τ : E →+* E)] E) (x y : W) :
    scaleForm τ θ b x y = θ * b x y := rfl

/-- A `τ`-sesquilinear form on an `E`-space with a nondegenerate behaviour. -/
def NondegForm (b : W →ₗ[E] W →ₛₗ[(τ : E →+* E)] E) : Prop :=
  (∀ x, (∀ y, b x y = 0) → x = 0) ∧ (∀ y, (∀ x, b x y = 0) → y = 0)

/-- Scaling a nondegenerate `τ`-sesquilinear form by a nonzero scalar keeps it nondegenerate. -/
theorem NondegForm.scale {b : W →ₗ[E] W →ₛₗ[(τ : E →+* E)] E} (h : NondegForm τ b) {θ : E}
    (hθ : θ ≠ 0) : NondegForm τ (scaleForm τ θ b) :=
  ⟨fun x hx => h.1 x fun y => by simpa [scaleForm_apply, hθ] using hx y,
   fun y hy => h.2 y fun x => by simpa [scaleForm_apply, hθ] using hy x⟩

/-- Classification on a single space: two nondegenerate `τ`-sesquilinear forms of the same kind
(alternating bilinear, or hermitian up to a scalar `θ`) are equivalent. -/
theorem twist_equiv_same [FiniteDimensional E W] (hτ2 : ∀ x, τ (τ x) = x)
    {b b' : W →ₗ[E] W →ₛₗ[(τ : E →+* E)] E} (hb : NondegForm τ b) (hb' : NondegForm τ b')
    (hkind : ((∀ x, τ x = x) ∧ (∀ w, b w w = 0) ∧ (∀ w, b' w w = 0)) ∨
      ((∃ x, τ x ≠ x) ∧ ∃ θ : E, θ ≠ 0 ∧ (∀ x y, θ * b y x = τ (θ * b x y)) ∧
        ∀ x y, θ * b' y x = τ (θ * b' x y))) :
    ∃ g : W ≃ₗ[E] W, ∀ x y, b' x y = b (g x) (g y) := by
  rcases hkind with ⟨hτ1, ha, ha'⟩ | ⟨⟨x₀, hx₀⟩, θ, hθ, hh, hh'⟩
  · let B0 : LinearMap.BilinForm E W := LinearMap.mk₂ E (fun x y => b x y)
      (fun x x' y => by rw [map_add, LinearMap.add_apply])
      (fun c x y => by simp)
      (fun x y y' => by rw [map_add])
      (fun c x y => by simp [hτ1])
    let B0' : LinearMap.BilinForm E W := LinearMap.mk₂ E (fun x y => b' x y)
      (fun x x' y => by rw [map_add, LinearMap.add_apply])
      (fun c x y => by simp)
      (fun x y y' => by rw [map_add])
      (fun c x y => by simp [hτ1])
    have hn : B0.Nondegenerate := ⟨fun x hx => hb.1 x hx, fun y hy => hb.2 y hy⟩
    have hn' : B0'.Nondegenerate := ⟨fun x hx => hb'.1 x hx, fun y hy => hb'.2 y hy⟩
    obtain ⟨g, hg⟩ := RandomGeneration.FormsWitt.alternating_equiv hn hn'
      (fun x => ha x) (fun x => ha' x)
    exact ⟨g, hg⟩
  · have hne : τ ≠ RingEquiv.refl E := fun h => hx₀ (by rw [h]; rfl)
    have hn := (hb.scale τ hθ)
    have hn' := (hb'.scale τ hθ)
    obtain ⟨g, hg⟩ := RandomGeneration.FormsWitt.hermitian_equiv (K := E) (V := W) τ hτ2 hne
      (B := scaleForm τ θ b) (B' := scaleForm τ θ b') ⟨hn.1, hn.2⟩ ⟨hn'.1, hn'.2⟩
      hh hh'
    refine ⟨g, fun x y => ?_⟩
    have := hg x y
    simp only [scaleForm_apply] at this
    exact mul_left_cancel₀ hθ this

/-- Classification across two spaces of the same dimension. -/
theorem twist_equiv {W' : Type*} [AddCommGroup W'] [Module E W'] [FiniteDimensional E W]
    [FiniteDimensional E W'] (hdim : Module.finrank E W' = Module.finrank E W)
    (hτ2 : ∀ x, τ (τ x) = x)
    {b : W →ₗ[E] W →ₛₗ[(τ : E →+* E)] E} {b' : W' →ₗ[E] W' →ₛₗ[(τ : E →+* E)] E}
    (hb : NondegForm τ b) (hb' : NondegForm τ b')
    (hkind : ((∀ x, τ x = x) ∧ (∀ w, b w w = 0) ∧ (∀ w, b' w w = 0)) ∨
      ((∃ x, τ x ≠ x) ∧ ∃ θ : E, θ ≠ 0 ∧ (∀ x y, θ * b y x = τ (θ * b x y)) ∧
        ∀ x y, θ * b' y x = τ (θ * b' x y))) :
    ∃ e : W' ≃ₗ[E] W, ∀ x y, b (e x) (e y) = b' x y := by
  let e0 : W' ≃ₗ[E] W := LinearEquiv.ofFinrankEq _ _ hdim
  let b'' : W →ₗ[E] W →ₛₗ[(τ : E →+* E)] E :=
    LinearMap.mk₂'ₛₗ (RingHom.id E) (τ : E →+* E) (fun x y => b' (e0.symm x) (e0.symm y))
      (fun x x' y => by simp [map_add])
      (fun c x y => by simp)
      (fun x y y' => by simp [map_add])
      (fun c x y => by simp)
  have hap : ∀ x y, b'' x y = b' (e0.symm x) (e0.symm y) := fun _ _ => rfl
  have hb'' : NondegForm τ b'' :=
    ⟨fun x hx => by
      have : e0.symm x = 0 := hb'.1 _ fun y => by simpa [hap] using hx (e0 y)
      simpa using this,
     fun y hy => by
      have : e0.symm y = 0 := hb'.2 _ fun x => by simpa [hap] using hy (e0 x)
      simpa using this⟩
  obtain ⟨g, hg⟩ := twist_equiv_same τ hτ2 hb hb''
    (by
      rcases hkind with ⟨h1, h2, h3⟩ | ⟨h1, θ, hθ, hh, hh'⟩
      · exact Or.inl ⟨h1, h2, fun w => h3 _⟩
      · exact Or.inr ⟨h1, θ, hθ, hh, fun x y => hh' (e0.symm x) (e0.symm y)⟩)
  refine ⟨e0.trans g, fun x y => ?_⟩
  have := hg (e0 x) (e0 y)
  rw [hap] at this
  simpa using this.symm

end Classify

section Pair

variable {K : Type*} [Field K] [Finite K] {E : Type*} [Field E] [Finite E] [Algebra K E]
  {V : Type*} [AddCommGroup V] [Module K V] {σ : K →+* K}
  {B : V →ₗ[K] V →ₛₗ[σ] K} {ρ : E →ₐ[K] Module.End K V}

/-- The trace commutes with an automorphism of `E` that restricts to `σ` on `K`. -/
theorem trace_tau (τ : E ≃+* E) (hστ : ∀ c, τ (algebraMap K E c) = algebraMap K E (σ c))
    (y : E) : Algebra.trace K E (τ y) = σ (Algebra.trace K E y) := by
  apply (algebraMap K E).injective
  have h1 := FiniteField.algebraMap_trace_eq_sum_pow K E (τ y)
  have h2 := FiniteField.algebraMap_trace_eq_sum_pow K E y
  rw [h1, ← hστ, h2, map_sum]
  simp [map_pow]

variable (τ : E ≃+* E) (hτ2 : ∀ x, τ (τ x) = x)
  (hadj : ∀ x v w, B (ρ x v) w = B v (ρ (τ x) w))
  (hστ : ∀ c, τ (algebraMap K E c) = algebraMap K E (σ c))

include hτ2 hadj hστ in
/-- Symmetry of the `E`-form: `B v u = ε σ (B u v)` gives `h v u = ε τ (h u v)`. -/
theorem twForm_swap (ε : K) (hB : ∀ u v, B v u = ε * σ (B u v)) (v w : V) :
    twForm B ρ w v = algebraMap K E ε * τ (twForm B ρ v w) := by
  refine twForm_eq B ρ fun x => ?_
  have hx : B v (ρ x w) = B (ρ (τ x) v) w := by rw [hadj (τ x) v w, hτ2]
  have h1 : B (ρ x w) v = ε * σ (Algebra.trace K E (τ x * twForm B ρ v w)) := by
    rw [hB v (ρ x w), hx, twForm_spec]
  have h2 : Algebra.trace K E (x * (algebraMap K E ε * τ (twForm B ρ v w))) =
      ε * Algebra.trace K E (x * τ (twForm B ρ v w)) := by
    rw [show x * (algebraMap K E ε * τ (twForm B ρ v w)) =
      ε • (x * τ (twForm B ρ v w)) by rw [Algebra.smul_def]; ring, map_smul, smul_eq_mul]
  rw [h2, h1]
  congr 1
  have hm : τ (τ x * twForm B ρ v w) = x * τ (twForm B ρ v w) := by rw [map_mul, hτ2]
  rw [← hm, trace_tau τ hστ]

include hτ2 hadj in
/-- If `τ = id` and `B` is alternating then so is the `E`-form. -/
theorem twForm_self_eq_zero (hτ1 : ∀ x, τ x = x) (hA : ∀ u, B u u = 0) (u : V) :
    twForm B ρ u u = 0 := by
  have key : ∀ x : E, Algebra.trace K E (x * x * twForm B ρ u u) = 0 := fun x => by
    have := twForm_spec B ρ (ρ x u) (ρ x u) 1
    simp only [map_one, Module.End.one_apply, one_mul] at this
    rw [hA] at this
    have h2 : twForm B ρ (ρ x u) (ρ x u) = x * x * twForm B ρ u u := by
      rw [twForm_smul_left, twForm_smul_right τ hτ2 hadj, hτ1]; ring
    rw [h2] at this
    simpa using this
  apply eq_of_trace_eq (K := K)
  intro y
  rw [mul_zero, map_zero]
  by_cases h2 : ringChar E = 2
  · obtain ⟨x, hx⟩ := FiniteField.isSquare_of_char_two h2 y
    rw [hx]; exact key x
  · have h2' : (2 : E) ≠ 0 := by
      intro h
      apply h2
      have : ringChar E ∣ 2 := ringChar.dvd (by simpa using h)
      have hp : (ringChar E).Prime := CharP.char_is_prime E _
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    have all : ∀ z : E, Algebra.trace K E (z * (2 * twForm B ρ u u)) = 0 := fun z => by
      have : z * (2 * twForm B ρ u u) = (z + 1) * (z + 1) * twForm B ρ u u -
          z * z * twForm B ρ u u - 1 * 1 * twForm B ρ u u := by ring
      rw [this, map_sub, map_sub, key (z + 1), key z, key 1]; simp
    have := all (y * 2⁻¹)
    rwa [show y * 2⁻¹ * (2 * twForm B ρ u u) = y * twForm B ρ u u by field_simp] at this

include hτ2 hadj in
/-- Nondegeneracy of the `E`-form from that of `B`. -/
theorem twBl_nondeg (hL : ∀ u, (∀ v, B u v = 0) → u = 0) (hR : ∀ v, (∀ u, B u v = 0) → v = 0) :
    NondegForm τ (twBl τ hτ2 hadj) :=
  ⟨fun x hx => hL (show V from x) fun w => by
    have h := trace_twBl τ hτ2 hadj x (show Tw ρ from w)
    rw [hx (show Tw ρ from w), map_zero] at h
    exact h.symm,
   fun y hy => hR (show V from y) fun u => by
    have h := trace_twBl τ hτ2 hadj (show Tw ρ from u) y
    rw [hy (show Tw ρ from u), map_zero] at h
    exact h.symm⟩

variable {ρ' : E →ₐ[K] Module.End K V}

include hτ2 hadj hστ in
/-- **Pairwise conjugacy.**  Two embeddings of `E` with the same adjoint involution `τ` are
conjugate by an isometry of `B`, provided the `E`-form is alternating (`τ = id`) or hermitian up
to a scalar (`τ ≠ id`). -/
theorem exists_twist_conj [Module.Finite K V]
    (hadj' : ∀ x v w, B (ρ' x v) w = B v (ρ' (τ x) w))
    (hL : ∀ u, (∀ v, B u v = 0) → u = 0) (hR : ∀ v, (∀ u, B u v = 0) → v = 0)
    (hkind : ((∀ x, τ x = x) ∧ (∀ u, B u u = 0)) ∨
      ((∃ x, τ x ≠ x) ∧ ∃ (ε : K) (θ : E), θ ≠ 0 ∧ τ θ = algebraMap K E ε * θ ∧
        ∀ u v, B v u = ε * σ (B u v))) :
    ∃ g : V ≃ₗ[K] V, (∀ u v, B (g u) (g v) = B u v) ∧ ∀ x v, g (ρ' x v) = ρ x (g v) := by
  haveI : FiniteDimensional K E := Module.Finite.of_finite
  haveI : FiniteDimensional E (Tw ρ) := Module.Finite.of_restrictScalars_finite K E (Tw ρ)
  haveI : FiniteDimensional E (Tw ρ') := Module.Finite.of_restrictScalars_finite K E (Tw ρ')
  have hdim : Module.finrank E (Tw ρ') = Module.finrank E (Tw ρ) := by
    have a := Module.finrank_mul_finrank K E (Tw ρ)
    have b := Module.finrank_mul_finrank K E (Tw ρ')
    have hpos : 0 < Module.finrank K E := Module.finrank_pos
    have : Module.finrank K (Tw ρ) = Module.finrank K (Tw ρ') := rfl
    rw [this, ← b] at a
    exact (Nat.eq_of_mul_eq_mul_left hpos a).symm
  obtain ⟨e, he⟩ := twist_equiv τ hdim hτ2 (b := twBl τ hτ2 hadj) (b' := twBl τ hτ2 hadj')
    (twBl_nondeg τ hτ2 hadj hL hR) (twBl_nondeg τ hτ2 hadj' hL hR) (by
      rcases hkind with ⟨h1, h2⟩ | ⟨h1, ε, θ, hθ, hθε, hB⟩
      · exact Or.inl ⟨h1, fun w => twForm_self_eq_zero τ hτ2 hadj h1 h2 _,
          fun w => twForm_self_eq_zero τ hτ2 hadj' h1 h2 _⟩
      · refine Or.inr ⟨h1, θ, hθ, fun x y => ?_, fun x y => ?_⟩
        · show θ * twForm B ρ _ _ = τ (θ * twForm B ρ _ _)
          rw [twForm_swap τ hτ2 hadj hστ ε hB, map_mul, hθε]; ring
        · show θ * twForm B ρ' _ _ = τ (θ * twForm B ρ' _ _)
          rw [twForm_swap τ hτ2 hadj' hστ ε hB, map_mul, hθε]; ring)
  refine ⟨e.restrictScalars K, fun u v => ?_, fun x v => e.map_smul x v⟩
  have h1 := trace_twBl τ hτ2 hadj (e u) (e v)
  have h2 := trace_twBl τ hτ2 hadj' u v
  rw [he u v] at h1
  exact h1.symm.trans h2

end Pair

section Intertwine

/-- A finite field has at most one involutive nontrivial ring automorphism (the automorphism group
is cyclic). -/
theorem ringEquiv_eq_of_sq_eq_one {L : Type*} [Field L] [Finite L] {α β : L ≃+* L}
    (hα : α ≠ 1) (hβ : β ≠ 1) (hα2 : ∀ x, α (α x) = x) (hβ2 : ∀ x, β (β x) = x) : α = β := by
  classical
  by_contra hne
  obtain ⟨p, hp⟩ := CharP.exists L
  haveI : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : Algebra (ZMod p) L := ZMod.algebra L p
  haveI : IsCyclic (L ≃ₐ[ZMod p] L) := inferInstance
  let f : (L ≃ₐ[ZMod p] L) →* (L ≃+* L) :=
    { toFun := fun g => g.toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => by
    refine ⟨AlgEquiv.ofRingEquiv (f := g) fun x => ?_, rfl⟩
    have := RingHom.ext_zmod ((g : L →+* L).comp (algebraMap (ZMod p) L)) (algebraMap (ZMod p) L)
    exact congrArg (fun h => h x) this
  haveI : IsCyclic (L ≃+* L) := isCyclic_of_surjective f hf
  haveI : Finite (L ≃+* L) := Finite.of_injective (fun g : L ≃+* L => (g : L → L))
    (fun a b h => RingEquiv.ext (congrFun h))
  haveI : Fintype (L ≃+* L) := Fintype.ofFinite _
  have hle := IsCyclic.card_pow_eq_one_le (α := L ≃+* L) (n := 2) (by norm_num)
  have hsub : ({1, α, β} : Finset (L ≃+* L)) ⊆ Finset.univ.filter (fun a => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ha with rfl | rfl | rfl
    · simp
    · ext x; simp [pow_two, hα2]
    · ext x; simp [pow_two, hβ2]
  have h3 : ({1, α, β} : Finset (L ≃+* L)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hα h.symm, fun h => hβ h.symm⟩
  have := Finset.card_le_card hsub
  omega

variable {K : Type*} [Field K] [Finite K] {E₁ E₂ : Type*} [Field E₁] [Finite E₁] [Field E₂]
  [Finite E₂] [Algebra K E₁] [Algebra K E₂]

/-- Two finite extensions of `K` of the same degree are isomorphic over `K` by an isomorphism
intertwining involutive automorphisms which are simultaneously trivial or nontrivial. -/
theorem exists_algEquiv_comm (hd : Module.finrank K E₁ = Module.finrank K E₂)
    {τ₁ : E₁ ≃+* E₁} {τ₂ : E₂ ≃+* E₂} (h₁ : ∀ x, τ₁ (τ₁ x) = x) (h₂ : ∀ x, τ₂ (τ₂ x) = x)
    (hid : (∀ x, τ₁ x = x) ↔ (∀ x, τ₂ x = x)) :
    ∃ φ : E₁ ≃ₐ[K] E₂, ∀ x, φ (τ₁ x) = τ₂ (φ x) := by
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := K) (K := E₁) (L := E₂)
    (by rw [hd])
  haveI : Module.Finite K E₁ := Module.Finite.of_finite
  haveI : Module.Finite K E₂ := Module.Finite.of_finite
  have hbij : Function.Bijective f := by
    have hinj : Function.Injective f := f.toRingHom.injective
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1
      (show Function.Injective f.toLinearMap from hinj)⟩
  let φ₀ : E₁ ≃ₐ[K] E₂ := AlgEquiv.ofBijective f hbij
  by_cases hτ : ∀ x, τ₁ x = x
  · refine ⟨φ₀, fun x => ?_⟩
    rw [hτ, (hid.1 hτ) (φ₀ x)]
  · have hτ' : ¬ ∀ x, τ₂ x = x := fun h => hτ (hid.2 h)
    let α : E₂ ≃+* E₂ := φ₀.symm.toRingEquiv.trans (τ₁.trans φ₀.toRingEquiv)
    have hα : α ≠ 1 := by
      intro h
      apply hτ
      intro x
      have := congrArg (fun g : E₂ ≃+* E₂ => g (φ₀ x)) h
      simp only [α] at this
      apply φ₀.injective
      simpa using this
    have hβ : τ₂ ≠ 1 := fun h => hτ' fun x => by rw [h]; rfl
    have hα2 : ∀ x, α (α x) = x := fun x => by simp [α, h₁]
    have := ringEquiv_eq_of_sq_eq_one hα hβ hα2 h₂
    refine ⟨φ₀, fun x => ?_⟩
    have h3 := congrArg (fun g : E₂ ≃+* E₂ => g (φ₀ x)) this
    simp only [α] at h3
    simpa using h3

end Intertwine

section PairTwo

variable {K : Type*} [Field K] [Finite K] {E₁ E₂ : Type*} [Field E₁] [Finite E₁] [Field E₂]
  [Finite E₂] [Algebra K E₁] [Algebra K E₂]
  {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V] {σ : K →+* K}
  {B : V →ₗ[K] V →ₛₗ[σ] K}

/-- **Pairwise conjugacy of field centres.**  Two embeddings `ρ₁, ρ₂` of finite fields of the same
`K`-degree into `End_K V`, whose elements have adjoints given by involutive automorphisms
`τ₁, τ₂` (simultaneously trivial or not), are conjugate by an isometry of `B`, provided the
`E₁`-form is alternating or hermitian up to a scalar. -/
theorem exists_twist_conj_pair (ρ₁ : E₁ →ₐ[K] Module.End K V) (ρ₂ : E₂ →ₐ[K] Module.End K V)
    (τ₁ : E₁ ≃+* E₁) (τ₂ : E₂ ≃+* E₂) (hτ₁ : ∀ x, τ₁ (τ₁ x) = x) (hτ₂ : ∀ x, τ₂ (τ₂ x) = x)
    (hadj₁ : ∀ x v w, B (ρ₁ x v) w = B v (ρ₁ (τ₁ x) w))
    (hadj₂ : ∀ x v w, B (ρ₂ x v) w = B v (ρ₂ (τ₂ x) w))
    (hστ : ∀ c, τ₁ (algebraMap K E₁ c) = algebraMap K E₁ (σ c))
    (hd : Module.finrank K E₁ = Module.finrank K E₂)
    (hid : (∀ x, τ₁ x = x) ↔ (∀ x, τ₂ x = x))
    (hL : ∀ u, (∀ v, B u v = 0) → u = 0) (hR : ∀ v, (∀ u, B u v = 0) → v = 0)
    (hkind : ((∀ x, τ₁ x = x) ∧ (∀ u, B u u = 0)) ∨
      ((∃ x, τ₁ x ≠ x) ∧ ∃ (ε : K) (θ : E₁), θ ≠ 0 ∧ τ₁ θ = algebraMap K E₁ ε * θ ∧
        ∀ u v, B v u = ε * σ (B u v))) :
    ∃ g : V ≃ₗ[K] V, (∀ u v, B (g u) (g v) = B u v) ∧
      ∃ φ : E₁ ≃ₐ[K] E₂, ∀ x v, g (ρ₂ (φ x) v) = ρ₁ x (g v) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_comm hd hτ₁ hτ₂ hid
  obtain ⟨g, hg, hg'⟩ := exists_twist_conj τ₁ hτ₁ hadj₁ hστ (ρ' := ρ₂.comp φ.toAlgHom)
    (fun x v w => by
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
      rw [hadj₂]
      show B v (ρ₂ (τ₂ (φ x)) w) = B v (ρ₂ (φ (τ₁ x)) w)
      rw [hφ x]) hL hR hkind
  exact ⟨g, hg, φ, fun x v => hg' x v⟩

end PairTwo

end NikolovSegal.MS.Forms
