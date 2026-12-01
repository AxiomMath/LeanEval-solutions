module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FormsWitt

/-!
# Zero counts of nondegenerate quadratic forms over finite fields

For a finite field `F` and `n`, the number of zeros of a quadratic form with nondegenerate polar
form on an `n`-dimensional `F`-space takes at most two values, depending only on `(|F|, n)`
(`quad_zero_two_values`).  Two classes by `FormsWitt.quadratic_two_classes`; the dependence on
`|F|` only is by transport along ring isomorphisms of finite fields.

This file is the point-counting engine of the quadratic kind of orbit count O2a
(`BLUEPRINT-MSForms.md` §3, `ctr2a_orbits_quad`): it shows that the two isometry classes of a
nondegenerate quadratic form over a finite field `F` (extension of `K`) are separated by
`zeroTraceCount` = (number of zeros, number of `x` with `Tr_{F/K} Q x = 1`), so that the invariants
`quadZeroCount`, `quadOneCount` of `Orbit2a/QuadPieces.lean` classify the self-adjoint pieces.

## Main definitions and results

* `TwSpace`, `twistQuad` : transport of a quadratic space along a ring isomorphism of the base field.
* `QIso`, `hypForm`, `hypSum` : isometry, hyperbolic plane `(a, b) ↦ a b`, and `H ⊥ R`.
* `exists_isotropic` : Chevalley–Warning, a quadratic form in `≥ 3` variables over a finite field has
  a nontrivial zero (via `quadPoly`).
* `exists_hyp_split` : a nondegenerate quadratic space with an isotropic vector splits off a
  hyperbolic plane.
* `quad_zero_two_values` : the zero count of nondegenerate forms takes at most two values.
* `quad_qiso_of_counts_dim_le_two`, `quad_qiso_of_counts`, `quad_class_counts_differ` : counting
  separation of the two classes, by induction on the dimension peeling off hyperbolic planes.
* `quad_zero_trace_two_values`, `quadF_equiv_of_counts`, `exists_quad_semilinear` : the version with
  the trace-one count, and semilinear transport.

References: Witt (1937); Lidl–Niederreiter, *Finite Fields*, Ch. 6 (quadratic forms over finite
fields, number of zeros); Kleidman–Liebeck, Ch. 2.  The classification of nondegenerate forms into
two classes is `RandomGeneration.FormsWitt.quadratic_two_classes`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open RandomGeneration.FormsWitt

section SameField

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- Isometric quadratic forms on the same space have the same number of zeros. -/
theorem card_zeros_eq_of_quadEquiv {Q Q' : QuadraticForm F W} (h : QuadEquiv Q Q') :
    Nat.card {x // Q x = 0} = Nat.card {x // Q' x = 0} := by
  obtain ⟨g, hg⟩ := h
  exact Nat.card_congr (g.toEquiv.subtypeEquiv (p := fun x => Q' x = 0)
    (q := fun y => Q y = 0) (fun x => by rw [hg]; rfl)).symm

/-- Over a fixed finite-dimensional space, nondegenerate-polar quadratic forms have at most two
zero counts. -/
theorem exists_two_zero_counts [Finite F] [FiniteDimensional F W] :
    ∃ z₀ z₁ : ℕ, ∀ Q : QuadraticForm F W, (QuadraticMap.polarBilin Q).Nondegenerate →
      Nat.card {x // Q x = 0} = z₀ ∨ Nat.card {x // Q x = 0} = z₁ := by
  by_cases hex : ∃ Q : QuadraticForm F W, (QuadraticMap.polarBilin Q).Nondegenerate
  · obtain ⟨Qa, ha⟩ := hex
    by_cases hall : ∀ Q : QuadraticForm F W, (QuadraticMap.polarBilin Q).Nondegenerate →
        QuadEquiv Qa Q
    · exact ⟨Nat.card {x // Qa x = 0}, Nat.card {x // Qa x = 0}, fun Q hQ =>
        Or.inl (card_zeros_eq_of_quadEquiv (hall Q hQ)).symm⟩
    · push Not at hall
      obtain ⟨Qb, hb, hnb⟩ := hall
      refine ⟨Nat.card {x // Qa x = 0}, Nat.card {x // Qb x = 0}, fun Q hQ => ?_⟩
      rcases quadratic_two_classes ha hb hQ with h | h | h
      · exact absurd h hnb
      · exact Or.inl (card_zeros_eq_of_quadEquiv h).symm
      · exact Or.inr (card_zeros_eq_of_quadEquiv h).symm
  · exact ⟨0, 0, fun Q hQ => absurd ⟨Q, hQ⟩ hex⟩

end SameField

section Transport

variable {F F₁ : Type*} [Field F] [Field F₁] (f : F ≃+* F₁) (W : Type*) [AddCommGroup W] [Module F W]

/-- `W` with the `F₁`-module structure obtained through `f.symm`. -/
def TwSpace (_f : F ≃+* F₁) (W : Type*) := W

variable {f W}

/-- The underlying element. -/
def TwSpace.val (x : TwSpace f W) : W := x

/-- Inclusion `W → TwSpace f W`. -/
def TwSpace.mk (x : W) : TwSpace f W := x

/-- `val` is a left inverse of `mk`. -/
@[simp] theorem TwSpace.val_mk (x : W) : (TwSpace.mk x : TwSpace f W).val = x := rfl

variable (f W)

/-- `TwSpace f W` inherits the additive group structure of `W`. -/
instance : AddCommGroup (TwSpace f W) := inferInstanceAs (AddCommGroup W)
/-- `TwSpace f W` inherits the original `F`-module structure of `W`. -/
instance : Module F (TwSpace f W) := inferInstanceAs (Module F W)
/-- `TwSpace f W` is an `F₁`-module via the ring isomorphism `f.symm : F₁ ≃+* F`. -/
instance : Module F₁ (TwSpace f W) := Module.compHom W (f.symm : F₁ →+* F)

variable {f W}

/-- `val` is additive. -/
@[simp] theorem TwSpace.val_add (x y : TwSpace f W) : (x + y).val = x.val + y.val := rfl
/-- `val` of an `F₁`-scalar multiple: the scalar acts through `f.symm`. -/
@[simp] theorem TwSpace.val_smul (c : F₁) (x : TwSpace f W) : (c • x).val = f.symm c • x.val := rfl
/-- `val` of an `F`-scalar multiple: the original scalar action. -/
@[simp] theorem TwSpace.val_smul' (c : F) (x : TwSpace f W) : (c • x).val = c • x.val := rfl

variable (f W)

/-- Transport of a quadratic form along `f`. -/
noncomputable def twistQuad (Q : QuadraticForm F W) : QuadraticForm F₁ (TwSpace f W) where
  toFun x := f (Q x.val)
  toFun_smul c x := by
    simp only [TwSpace.val_smul, QuadraticMap.map_smul, smul_eq_mul, map_mul, f.apply_symm_apply]
  exists_companion' := by
    obtain ⟨B, hB⟩ := Q.exists_companion
    refine ⟨LinearMap.mk₂ F₁ (fun x y => f (B x.val y.val)) ?_ ?_ ?_ ?_, ?_⟩
    · intro x x' y
      simp only [TwSpace.val_add, map_add, LinearMap.add_apply]
    · intro c x y
      simp only [TwSpace.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
        f.apply_symm_apply]
    · intro x y y'
      simp only [TwSpace.val_add, map_add]
    · intro c x y
      simp only [TwSpace.val_smul, map_smul, smul_eq_mul, map_mul, f.apply_symm_apply]
    · intro x y
      simp only [LinearMap.mk₂_apply, TwSpace.val_add]
      rw [hB, map_add, map_add]

variable {f W}

/-- The twisted quadratic form is `f (Q x)` on the underlying vector. -/
theorem twistQuad_apply (Q : QuadraticForm F W) (x : TwSpace f W) :
    twistQuad f W Q x = f (Q x.val) := rfl

/-- The polar form of the twisted quadratic form is `f` applied to the polar form of `Q`. -/
theorem twistQuad_polar (Q : QuadraticForm F W) (x y : TwSpace f W) :
    QuadraticMap.polar (twistQuad f W Q) x y = f (QuadraticMap.polar Q x.val y.val) := by
  simp only [QuadraticMap.polar, twistQuad_apply, map_sub, TwSpace.val_add]

/-- Transport along a field isomorphism preserves nondegeneracy of the polar form. -/
theorem twistQuad_nondeg (Q : QuadraticForm F W) (h : (QuadraticMap.polarBilin Q).Nondegenerate) :
    (QuadraticMap.polarBilin (twistQuad f W Q)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have e : x.val = 0 := h.1 x.val fun y => by
      have := hx (TwSpace.mk y)
      rw [QuadraticMap.polarBilin_apply_apply, twistQuad_polar, TwSpace.val_mk] at this
      rw [QuadraticMap.polarBilin_apply_apply]
      exact f.injective (by rw [this, map_zero])
    exact e
  · have e : y.val = 0 := h.2 y.val fun x => by
      have := hy (TwSpace.mk x)
      rw [QuadraticMap.polarBilin_apply_apply, twistQuad_polar, TwSpace.val_mk] at this
      rw [QuadraticMap.polarBilin_apply_apply]
      exact f.injective (by rw [this, map_zero])
    exact e

/-- Transport along a field isomorphism preserves the number of zeros of a quadratic form. -/
theorem card_zeros_twist (Q : QuadraticForm F W) :
    Nat.card {x : TwSpace f W // twistQuad f W Q x = 0} = Nat.card {x : W // Q x = 0} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    rw [twistQuad_apply]; exact map_eq_zero f)

/-- The twisted space `TwSpace f W` is finite-dimensional over `F₁` when `W` is over `F`. -/
theorem finite_twSpace [Module.Finite F W] : Module.Finite F₁ (TwSpace f W) := by
  haveI : Module.Finite F (TwSpace f W) := inferInstanceAs (Module.Finite F W)
  have hsc : ∀ (c : F) (x : TwSpace f W), f c • x = c • x := fun c x => by
    show (f.symm (f c)) • x.val = c • x.val
    rw [f.symm_apply_apply]
  exact Module.Finite.of_basis ((Module.finBasis F (TwSpace f W)).mapCoeffs f hsc)

/-- The twisted space has the same dimension over `F₁` as `W` has over `F`. -/
theorem finrank_twSpace [Module.Finite F W] :
    Module.finrank F₁ (TwSpace f W) = Module.finrank F W := by
  haveI : Module.Finite F (TwSpace f W) := inferInstanceAs (Module.Finite F W)
  have hsc : ∀ (c : F) (x : TwSpace f W), f c • x = c • x := fun c x => by
    show (f.symm (f c)) • x.val = c • x.val
    rw [f.symm_apply_apply]
  have := Module.finrank_eq_card_basis ((Module.finBasis F (TwSpace f W)).mapCoeffs f hsc)
  rw [this, Fintype.card_fin]
  rfl

end Transport

section Comp

variable {F : Type*} [Field F] {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N]
  [Module F N]

/-- General fact: precomposing a quadratic form with a linear equivalence preserves nondegeneracy of the
polar form. -/
theorem comp_equiv_nondeg (g : M ≃ₗ[F] N) (Q : QuadraticForm F N)
    (h : (QuadraticMap.polarBilin Q).Nondegenerate) :
    (QuadraticMap.polarBilin (Q.comp (g : M →ₗ[F] N))).Nondegenerate := by
  have hp : ∀ x y, QuadraticMap.polar (Q.comp (g : M →ₗ[F] N)) x y = QuadraticMap.polar Q (g x) (g y) := by
    intro x y
    simp [QuadraticMap.polar, QuadraticMap.comp_apply]
  refine ⟨fun x hx => g.injective ?_, fun y hy => g.injective ?_⟩
  · rw [map_zero]
    refine h.1 _ fun y => ?_
    have := hx (g.symm y)
    rw [QuadraticMap.polarBilin_apply_apply, hp, g.apply_symm_apply] at this
    rwa [QuadraticMap.polarBilin_apply_apply]
  · rw [map_zero]
    refine h.2 _ fun x => ?_
    have := hy (g.symm x)
    rw [QuadraticMap.polarBilin_apply_apply, hp, g.apply_symm_apply] at this
    rwa [QuadraticMap.polarBilin_apply_apply]

/-- General fact: precomposing a quadratic form with a linear equivalence preserves its number of zeros. -/
theorem card_zeros_comp_equiv (g : M ≃ₗ[F] N) (Q : QuadraticForm F N) :
    Nat.card {x // Q.comp (g : M →ₗ[F] N) x = 0} = Nat.card {y // Q y = 0} :=
  Nat.card_congr (g.toEquiv.subtypeEquiv (fun x => by simp [QuadraticMap.comp_apply]))

end Comp

/-- **Zero counts depend only on `(|F|, dim)` up to two values.** -/
theorem quad_zero_two_values (q n : ℕ) :
    ∃ z₀ z₁ : ℕ, ∀ (F : Type) [Field F] [Finite F] (W : Type) [AddCommGroup W] [Module F W]
      [Module.Finite F W], Nat.card F = q → Module.finrank F W = n →
      ∀ Q : QuadraticForm F W, (QuadraticMap.polarBilin Q).Nondegenerate →
        Nat.card {x // Q x = 0} = z₀ ∨ Nat.card {x // Q x = 0} = z₁ := by
  by_cases hex : ∃ (F₁ : Type) (_ : Field F₁) (_ : Finite F₁), Nat.card F₁ = q
  · obtain ⟨F₁, i1, i2, hq⟩ := hex
    obtain ⟨z₀, z₁, hz⟩ := exists_two_zero_counts (F := F₁) (W := Fin n → F₁)
    refine ⟨z₀, z₁, fun F _ _ W _ _ _ hF hW Q hQ => ?_⟩
    haveI := Fintype.ofFinite F
    haveI := Fintype.ofFinite F₁
    let f : F ≃+* F₁ := FiniteField.ringEquivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hF, hq])
    haveI := finite_twSpace (f := f) (W := W)
    let g : TwSpace f W ≃ₗ[F₁] (Fin n → F₁) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [finrank_twSpace, hW]; simp)
    have h1 := twistQuad_nondeg (f := f) Q hQ
    have h2 := comp_equiv_nondeg g.symm (twistQuad f W Q) h1
    have h3 := card_zeros_comp_equiv g.symm (twistQuad f W Q)
    have h4 := card_zeros_twist (f := f) (W := W) Q
    rcases hz _ h2 with h | h
    · exact Or.inl (by rw [← h4, ← h3]; exact h)
    · exact Or.inr (by rw [← h4, ← h3]; exact h)
  · exact ⟨0, 0, fun F _ hF W _ _ _ hFq => absurd ⟨F, inferInstance, hF, hFq⟩ hex⟩



/-! ### Separating the two classes by point counts -/

section Separation

universe u v

variable {F : Type v} [Field F]

/-- Isometry of quadratic spaces (with the map going `W₂ → W₁`). -/
def QIso {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂]
    (Q₁ : QuadraticForm F W₁) (Q₂ : QuadraticForm F W₂) : Prop :=
  ∃ g : W₂ ≃ₗ[F] W₁, ∀ y, Q₁ (g y) = Q₂ y

variable (F) in
/-- The hyperbolic plane `(a, b) ↦ a * b`. -/
noncomputable def hypForm : QuadraticForm F (F × F) :=
  QuadraticMap.linMulLin (LinearMap.fst F F F) (LinearMap.snd F F F)

/-- Orthogonal sum of a hyperbolic plane and `QR`. -/
noncomputable def hypSum {R : Type*} [AddCommGroup R] [Module F R] (QR : QuadraticForm F R) :
    QuadraticForm F ((F × F) × R) :=
  (hypForm F).prod QR

/-- Evaluation of the hyperbolic sum: `((a, b), r) ↦ a * b + QR r`. -/
theorem hypSum_apply {R : Type*} [AddCommGroup R] [Module F R] (QR : QuadraticForm F R)
    (z : (F × F) × R) : hypSum QR z = z.1.1 * z.1.2 + QR z.2 := by
  simp [hypSum, hypForm, QuadraticMap.prod_apply, QuadraticMap.linMulLin_apply]

/-- Isometric quadratic spaces have equally many vectors whose value satisfies a given predicate `φ`. -/
theorem QIso.card_pred {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂]
    [Module F W₂] {Q₁ : QuadraticForm F W₁} {Q₂ : QuadraticForm F W₂} (h : QIso Q₁ Q₂)
    (φ : F → Prop) : Nat.card {x // φ (Q₁ x)} = Nat.card {x // φ (Q₂ x)} := by
  obtain ⟨g, hg⟩ := h
  exact Nat.card_congr (g.toEquiv.subtypeEquiv (p := fun x => φ (Q₂ x))
    (q := fun y => φ (Q₁ y)) (fun x => by show φ (Q₂ x) ↔ φ (Q₁ (g x)); rw [hg])).symm

/-- An isometry `Q₁ ≅ Q₂` induces an isometry of the hyperbolic sums `H ⊥ Q₁ ≅ H ⊥ Q₂`. -/
theorem QIso.hypSum {R₁ R₂ : Type*} [AddCommGroup R₁] [Module F R₁] [AddCommGroup R₂]
    [Module F R₂] {Q₁ : QuadraticForm F R₁} {Q₂ : QuadraticForm F R₂} (h : QIso Q₁ Q₂) :
    QIso (hypSum Q₁) (hypSum Q₂) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨(LinearEquiv.refl F (F × F)).prodCongr g, fun z => ?_⟩
  simp [hypSum_apply, hg]

/-- `QIso` is transitive. -/
theorem QIso.trans {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂]
    [Module F W₂] [AddCommGroup W₃] [Module F W₃] {Q₁ : QuadraticForm F W₁}
    {Q₂ : QuadraticForm F W₂} {Q₃ : QuadraticForm F W₃} (h : QIso Q₁ Q₂) (h' : QIso Q₂ Q₃) :
    QIso Q₁ Q₃ := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨g'.trans g, fun y => by simp [hg, hg']⟩

/-- `QIso` is symmetric. -/
theorem QIso.symm {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂]
    [Module F W₂] {Q₁ : QuadraticForm F W₁} {Q₂ : QuadraticForm F W₂} (h : QIso Q₁ Q₂) :
    QIso Q₂ Q₁ := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g.symm, fun y => by rw [← hg]; simp⟩

/-- Elementary counting identity over a finite field `F`: summing `g` over all products `a * b` (with
`a, b ∈ F`) plus over all of `F` gives `|F| * g 0 + |F| * ∑ s, g s`.  (Each nonzero value is taken
`|F| - 1` times as a product, `0` is taken `2|F| - 1` times.) -/
theorem sum_mul_hyp [Fintype F] (g : F → ℕ) :
    ∑ a : F, ∑ b : F, g (a * b) + ∑ s, g s = Fintype.card F * g 0 + Fintype.card F * ∑ s, g s := by
  classical
  have h : ∀ a : F, ∑ b : F, g (a * b) =
      if a = 0 then Fintype.card F * g 0 else ∑ s, g s := by
    intro a
    split_ifs with ha
    · simp [ha]
    · exact Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ => rfl)
  simp_rw [h]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
  have : ∑ a ∈ Finset.univ.erase (0 : F), (if a = 0 then Fintype.card F * g 0 else ∑ s, g s) =
      (Fintype.card F - 1) * ∑ s, g s := by
    rw [Finset.sum_congr rfl (g := fun _ => ∑ s, g s) (fun a ha => by
      rw [if_neg (Finset.ne_of_mem_erase ha)])]
    simp
  rw [this, if_pos rfl]
  have hq : 0 < Fintype.card F := Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hq).symm⟩
  rw [hk]
  simp only [Nat.add_sub_cancel]
  ring

/-- **Counting recursion for `H ⊥ R`.** For any predicate `φ` on values,
`N_φ(H ⊥ R) + |R| |φ| = q (|R| |φ| + N_φ(R))`. -/
theorem card_pred_hypSum [Finite F] {R : Type*} [AddCommGroup R] [Module F R] [Finite R]
    (QR : QuadraticForm F R) (φ : F → Prop) :
    Nat.card {z : (F × F) × R // φ (hypSum QR z)} + Nat.card R * Nat.card {c // φ c} =
      Nat.card F * (Nat.card R * Nat.card {c // φ c} + Nat.card {r // φ (QR r)}) := by
  classical
  haveI := Fintype.ofFinite F
  haveI := Fintype.ofFinite R
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type, hypSum_apply]
  -- per `r`
  have key : ∀ r : R, (∑ a : F, ∑ b : F, (if φ (a * b + QR r) then (1 : ℕ) else 0)) +
      (∑ s : F, if φ s then (1 : ℕ) else 0) =
      Fintype.card F * (if φ (QR r) then (1 : ℕ) else 0) +
        Fintype.card F * ∑ s : F, if φ s then (1 : ℕ) else 0 := by
    intro r
    have := sum_mul_hyp (F := F) (fun s => if φ (s + QR r) then (1 : ℕ) else 0)
    rw [zero_add] at this
    have e : ∑ s : F, (if φ (s + QR r) then (1 : ℕ) else 0) = ∑ s : F, if φ s then (1 : ℕ) else 0 :=
      Fintype.sum_equiv (Equiv.addRight (QR r)) _ _ (fun _ => rfl)
    rw [e] at this
    exact this
  have h2 : ∑ r : R, ((∑ a : F, ∑ b : F, (if φ (a * b + QR r) then (1 : ℕ) else 0)) +
      (∑ s : F, if φ s then (1 : ℕ) else 0)) = ∑ r : R, (Fintype.card F * (if φ (QR r) then (1 : ℕ) else 0) +
        Fintype.card F * ∑ s : F, if φ s then (1 : ℕ) else 0) :=
    Finset.sum_congr rfl (fun r _ => key r)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have swap : ∑ a : F, ∑ b : F, ∑ r : R, (if φ (a * b + QR r) then (1 : ℕ) else 0) =
      ∑ r : R, ∑ a : F, ∑ b : F, (if φ (a * b + QR r) then (1 : ℕ) else 0) := by
    refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm) Finset.sum_comm
  rw [swap]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  rw [h2]
  ring

/-- General fact: expansion of a quadratic form on a finite sum, `Q (∑ vᵢ) = ∑ Q vᵢ + ∑_{i<j} polar Q vᵢ vⱼ`
over a linearly ordered index set. -/
theorem quad_sum_eq {W : Type*} [AddCommGroup W] [Module F W] {ι : Type*} [LinearOrder ι]
    (Q : QuadraticForm F W) (v : ι → W) (s : Finset ι) :
    Q (∑ i ∈ s, v i) = ∑ i ∈ s, Q (v i) +
      ∑ i ∈ s, ∑ j ∈ s with i < j, QuadraticMap.polar Q (v i) (v j) := by
  refine Finset.induction_on_max s (by simp) ?_
  intro a s ha ih
  · have han : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have hpol : QuadraticMap.polar Q (v a) (∑ i ∈ s, v i) =
        ∑ i ∈ s, QuadraticMap.polar Q (v i) (v a) := by
      have := map_sum (QuadraticMap.polarBilin Q (v a)) v s
      simp only [QuadraticMap.polarBilin_apply_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => QuadraticMap.polar_comm _ _ _
    rw [Finset.sum_insert han, QuadraticMap.map_add Q, ih, hpol]
    simp only [Finset.sum_filter, Finset.sum_insert han]
    have h1 : ∀ i ∈ s, (if i < a then QuadraticMap.polar Q (v i) (v a) else 0) +
        ∑ j ∈ s, (if i < j then QuadraticMap.polar Q (v i) (v j) else 0) =
        QuadraticMap.polar Q (v i) (v a) +
        ∑ j ∈ s, (if i < j then QuadraticMap.polar Q (v i) (v j) else 0) := by
      intro i hi
      rw [if_pos (ha i hi)]
    have h2 : ∑ j ∈ s, (if a < j then QuadraticMap.polar Q (v a) (v j) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => if_neg (not_lt.mpr (ha j hj).le)
    rw [Finset.sum_congr rfl h1, h2, Finset.sum_add_distrib]
    simp only [if_neg (lt_irrefl a)]
    ring

/-- The quadratic polynomial of `Q` in coordinates of a basis indexed by `Fin n`. -/
noncomputable def quadPoly {W : Type*} [AddCommGroup W] [Module F W] {n : ℕ}
    (Q : QuadraticForm F W) (b : Fin n → W) : MvPolynomial (Fin n) F :=
  ∑ i, MvPolynomial.C (Q (b i)) * MvPolynomial.X i ^ 2 +
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      MvPolynomial.C (QuadraticMap.polar Q (b i) (b j)) * MvPolynomial.X i * MvPolynomial.X j

/-- Evaluating `quadPoly Q b` at `x` gives `Q (∑ xᵢ bᵢ)`. -/
theorem quadPoly_eval {W : Type*} [AddCommGroup W] [Module F W] {n : ℕ}
    (Q : QuadraticForm F W) (b : Fin n → W) (x : Fin n → F) :
    MvPolynomial.eval x (quadPoly Q b) = Q (∑ i, x i • b i) := by
  rw [quad_sum_eq]
  simp only [quadPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_pow, QuadraticMap.map_smul, smul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul]
    ring

/-- The polynomial `quadPoly Q b` has total degree at most `2` (needed for Chevalley–Warning). -/
theorem quadPoly_totalDegree_le {W : Type*} [AddCommGroup W] [Module F W] {n : ℕ}
    (Q : QuadraticForm F W) (b : Fin n → W) : (quadPoly Q b).totalDegree ≤ 2 := by
  apply MvPolynomial.IsHomogeneous.totalDegree_le
  refine MvPolynomial.IsHomogeneous.add (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_)
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.IsHomogeneous.sum _ _ _
      fun j _ => ?_)
  · exact MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _
  · have := (MvPolynomial.isHomogeneous_C_mul_X (QuadraticMap.polar Q (b i) (b j)) i).mul
      (MvPolynomial.isHomogeneous_X (R := F) j)
    simpa using this

/-- **Isotropic vector** (Chevalley–Warning): a quadratic form on a finite-dimensional space of
dimension `≥ 3` over a finite field has a nonzero zero. -/
theorem exists_isotropic [Finite F] {W : Type*} [AddCommGroup W] [Module F W]
    [Module.Finite F W] (Q : QuadraticForm F W) (hn : 3 ≤ Module.finrank F W) :
    ∃ v : W, v ≠ 0 ∧ Q v = 0 := by
  classical
  haveI := Fintype.ofFinite F
  set n := Module.finrank F W with hn'
  let b := Module.finBasisOfFinrankEq F W (rfl : Module.finrank F W = n)
  obtain ⟨p, hp⟩ := CharP.exists F
  have hdvd := char_dvd_card_solutions p (f := quadPoly Q b)
    (lt_of_le_of_lt (quadPoly_totalDegree_le Q b) (by rw [Fintype.card_fin]; omega))
  have hp1 : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right (by
    rintro rfl
    haveI := CharP.charP_to_charZero F
    haveI := CharZero.infinite F
    exact not_finite F)
  have hone : 1 < Fintype.card { x : Fin n → F // MvPolynomial.eval x (quadPoly Q b) = 0 } := by
    have hpos : 0 < Fintype.card { x : Fin n → F // MvPolynomial.eval x (quadPoly Q b) = 0 } :=
      Fintype.card_pos_iff.mpr ⟨⟨0, by rw [quadPoly_eval]; simp⟩⟩
    by_contra hle
    have h1 : Fintype.card { x : Fin n → F // MvPolynomial.eval x (quadPoly Q b) = 0 } = 1 := by
      omega
    rw [h1] at hdvd
    exact hp1.one_lt.ne' (Nat.dvd_one.mp hdvd)
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := Fintype.exists_pair_of_one_lt_card hone
  have : ∃ z : Fin n → F, z ≠ 0 ∧ MvPolynomial.eval z (quadPoly Q b) = 0 := by
    by_cases hx0 : x = 0
    · exact ⟨y, fun h => hxy (by simp [hx0, h]), hy⟩
    · exact ⟨x, hx0, hx⟩
  obtain ⟨z, hz0, hz⟩ := this
  refine ⟨∑ i, z i • b i, ?_, by rw [← quadPoly_eval]; exact hz⟩
  intro h
  apply hz0
  funext i
  have h2 : b.equivFun.symm z = 0 := by rw [Module.Basis.equivFun_symm_apply]; exact h
  have := b.equivFun.symm.injective (h2.trans (map_zero b.equivFun.symm).symm)
  exact congrFun this i

/-- Splitting off a hyperbolic plane from an isotropic vector. -/
theorem exists_hyp_split_of_isotropic [Finite F] {W : Type u} [AddCommGroup W] [Module F W]
    [Module.Finite F W] (Q : QuadraticForm F W) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (v : W) (hv : v ≠ 0) (hQv : Q v = 0) :
    ∃ (R : Type u) (_ : AddCommGroup R) (_ : Module F R) (_ : Module.Finite F R)
      (QR : QuadraticForm F R), (QuadraticMap.polarBilin QR).Nondegenerate ∧
      Module.finrank F R + 2 = Module.finrank F W ∧ QIso Q (hypSum QR) := by
  classical
  obtain ⟨w, hvw, hQw⟩ : ∃ w : W, QuadraticMap.polar Q v w = 1 ∧ Q w = 0 := by
    obtain ⟨w0, hw0⟩ : ∃ w0, QuadraticMap.polar Q v w0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (hQ.1 v fun y => by simpa [QuadraticMap.polarBilin_apply_apply] using h y)
    obtain ⟨w1, h1⟩ : ∃ w1 : W, QuadraticMap.polar Q v w1 = 1 :=
      ⟨(QuadraticMap.polar Q v w0)⁻¹ • w0, by
        rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hw0]⟩
    have hvv : QuadraticMap.polar Q v v = 0 := by
      rw [QuadraticMap.polar_self, hQv]; simp
    refine ⟨w1 + (-Q w1) • v, ?_, ?_⟩
    · rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, h1, hvv]; simp
    · rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_comm, h1, hQv]
      simp
  have hvv : QuadraticMap.polar Q v v = 0 := by
    rw [QuadraticMap.polar_self, hQv]; simp
  have hwv : QuadraticMap.polar Q w v = 1 := by rw [QuadraticMap.polar_comm]; exact hvw
  have hww : QuadraticMap.polar Q w w = 0 := by
    rw [QuadraticMap.polar_self, hQw]; simp
  have hpc : ∀ (R : Submodule F W) (x y : R),
      QuadraticMap.polar (Q.comp R.subtype) x y = QuadraticMap.polar Q (x : W) (y : W) := by
    intro R x y; simp [QuadraticMap.polar]
  let φ : W →ₗ[F] F × F :=
    ((QuadraticMap.polarBilin Q).flip v).prod ((QuadraticMap.polarBilin Q).flip w)
  let R : Submodule F W := LinearMap.ker φ
  have hmem : ∀ z : W, z ∈ R ↔ QuadraticMap.polar Q z v = 0 ∧ QuadraticMap.polar Q z w = 0 := by
    intro z
    simp [R, φ, LinearMap.mem_ker, Prod.ext_iff, QuadraticMap.polarBilin_apply_apply]
  let g0 : F × F →ₗ[F] W :=
    (LinearMap.toSpanSingleton F W v).coprod (LinearMap.toSpanSingleton F W w)
  let g : ((F × F) × R) →ₗ[F] W := g0.coprod R.subtype
  have hg : ∀ a b (r : R), g ((a, b), r) = a • v + b • w + (r : W) := by
    intro a b r; simp [g, g0]
  have hpolr : ∀ (r : R), QuadraticMap.polar Q v (r : W) = 0 ∧ QuadraticMap.polar Q w (r : W) = 0 := by
    intro r
    obtain ⟨h1, h2⟩ := (hmem r).1 r.2
    exact ⟨by rw [QuadraticMap.polar_comm]; exact h1, by rw [QuadraticMap.polar_comm]; exact h2⟩
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, r⟩ h
    rw [hg] at h
    obtain ⟨hr1, hr2⟩ := (hmem r).1 r.2
    have e1 := congrArg (fun z => QuadraticMap.polar Q z v) h
    have e2 := congrArg (fun z => QuadraticMap.polar Q z w) h
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, smul_eq_mul, hvv, hwv,
      hr1, hr2, hvw, hww, QuadraticMap.polar_zero_left] at e1 e2
    have hb : b = 0 := by simpa using e1
    have ha : a = 0 := by simpa using e2
    subst ha; subst hb
    simp only [zero_smul, zero_add] at h
    have : r = 0 := Subtype.ext h
    simp [this]
  have hsurj : Function.Surjective g := by
    intro z
    refine ⟨((QuadraticMap.polar Q z w, QuadraticMap.polar Q z v),
      ⟨z - QuadraticMap.polar Q z w • v - QuadraticMap.polar Q z v • w, ?_⟩), ?_⟩
    · rw [hmem]
      simp only [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, smul_eq_mul, hvv, hwv,
        hvw, hww]
      constructor <;> ring
    · rw [hg]; simp
  have hQg : ∀ y, Q (g y) = hypSum (Q.comp R.subtype) y := by
    rintro ⟨⟨a, b⟩, r⟩
    rw [hg, hypSum_apply, QuadraticMap.comp_apply]
    obtain ⟨hr1, hr2⟩ := hpolr r
    rw [QuadraticMap.map_add Q, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_left, hr1, hr2, QuadraticMap.map_add Q, QuadraticMap.map_smul,
      QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hQv,
      hQw, hvw]
    simp
  let e : ((F × F) × R) ≃ₗ[F] W := LinearEquiv.ofBijective g ⟨hinj, hsurj⟩
  have hperp : ∀ x : R, (∀ y : R, QuadraticMap.polar Q (x : W) (y : W) = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    refine hQ.1 (x : W) fun z => ?_
    obtain ⟨⟨⟨a, b⟩, r⟩, rfl⟩ := hsurj z
    rw [hg]
    obtain ⟨hx1, hx2⟩ := (hmem x).1 x.2
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_right, smul_eq_mul, hx1, hx2, hx r]
    simp
  refine ⟨R, inferInstance, inferInstance, inferInstance, Q.comp R.subtype, ⟨?_, ?_⟩, ?_, e, hQg⟩
  · intro x hx
    exact hperp x fun y => by
      have := hx y
      rwa [QuadraticMap.polarBilin_apply_apply, hpc] at this
  · intro y hy
    exact hperp y fun x => by
      rw [QuadraticMap.polar_comm]
      have := hy x
      rwa [QuadraticMap.polarBilin_apply_apply, hpc] at this
  · have := e.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at this
    omega

/-- **Hyperbolic splitting.**  A quadratic form with nondegenerate polar form on a
finite-dimensional space of dimension `≥ 3` over a finite field has an isotropic vector
(Chevalley–Warning), hence splits off a hyperbolic plane: `Q ≅ H ⊥ Q|_R` with `Q|_R` again
nondegenerate. -/
theorem exists_hyp_split [Finite F] {W : Type u} [AddCommGroup W] [Module F W]
    [Module.Finite F W] (Q : QuadraticForm F W) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hn : 3 ≤ Module.finrank F W) :
    ∃ (R : Type u) (_ : AddCommGroup R) (_ : Module F R) (_ : Module.Finite F R)
      (QR : QuadraticForm F R), (QuadraticMap.polarBilin QR).Nondegenerate ∧
      Module.finrank F R + 2 = Module.finrank F W ∧ QIso Q (hypSum QR) := by
  obtain ⟨v, hv, hQv⟩ := exists_isotropic Q hn
  exact exists_hyp_split_of_isotropic Q hQ v hv hQv

section Counts

variable {K : Type*} [Field K] [Algebra K F]


/-- For a finite field extension `F/K` of finite fields with `char F ≠ 2`, the number of elements of
trace `1` is odd. -/
theorem odd_card_trace_one [Finite F] [Finite K] (h2 : ringChar F ≠ 2) :
    Odd (Nat.card {c : F // Algebra.trace K F c = 1}) := by
  classical
  haveI := Fintype.ofFinite F
  haveI := Module.finite_of_finite K (M := F)
  obtain ⟨t0, ht0⟩ := Algebra.trace_surjective K F 1
  let e : {c : F // Algebra.trace K F c = 1} ≃ (LinearMap.ker (Algebra.trace K F)) :=
    { toFun := fun c => ⟨c.1 - t0, by simp [LinearMap.mem_ker, c.2, ht0]⟩
      invFun := fun d => ⟨d.1 + t0, by
        have := d.2; rw [LinearMap.mem_ker] at this; simp [this, ht0]⟩
      left_inv := fun c => by ext; simp
      right_inv := fun d => by ext; simp }
  rw [Nat.card_congr e]
  have hdvd : Nat.card (LinearMap.ker (Algebra.trace K F)) ∣ Nat.card F :=
    AddSubgroup.card_addSubgroup_dvd_card (LinearMap.ker (Algebra.trace K F)).toAddSubgroup
  have hodd : Odd (Nat.card F) := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two h2)
  exact hodd.of_dvd_nat hdvd

/-- Counting `Tr (b x²) = 1` in odd characteristic: there is an odd integer `S` such that for every
`b ≠ 0` the count equals `#{Tr c = 1} + χ(b) S`, with `χ` the quadratic character of `F`. -/
theorem card_trace_sq_eq [Fintype F] [DecidableEq F] [Finite K] (h2 : ringChar F ≠ 2) :
    ∃ S : ℤ, (Odd S) ∧ ∀ b : F, b ≠ 0 →
      (Nat.card {x : F // Algebra.trace K F (b * (x * x)) = 1} : ℤ) =
        Nat.card {c : F // Algebra.trace K F c = 1} + (quadraticChar F b) * S := by
  classical
  haveI := Module.finite_of_finite K (M := F)
  set T : Finset F := Finset.univ.filter (fun c => Algebra.trace K F c = 1) with hT
  have hTc : Nat.card {c : F // Algebra.trace K F c = 1} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hT0 : ∀ c ∈ T, c ≠ 0 := by
    intro c hc
    rintro rfl
    simp [hT] at hc
  refine ⟨∑ c ∈ T, quadraticChar F c, ?_, fun b hb => ?_⟩
  · have hodd := odd_card_trace_one (K := K) h2
    rw [hTc] at hodd
    have hev : Even ((∑ c ∈ T, quadraticChar F c) - (T.card : ℤ)) := by
      have : (∑ c ∈ T, quadraticChar F c) - (T.card : ℤ) =
          ∑ c ∈ T, (quadraticChar F c - 1) := by
        simp [Finset.sum_sub_distrib]
      rw [this]
      refine Finset.even_sum _ fun c hc => ?_
      rcases quadraticChar_dichotomy (hT0 c hc) with h | h
      · simp [h]
      · rw [h]; exact ⟨-1, by norm_num⟩
    have hoddZ : Odd (T.card : ℤ) := by exact_mod_cast hodd
    have := hev.add_odd hoddZ
    simpa using this
  · rw [hTc, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => b * (x * x)) (t := T)]
    · push_cast
      have : ∀ c ∈ T, (((Finset.univ.filter (fun x : F => Algebra.trace K F (b * (x * x)) = 1)).filter
          (fun x => b * (x * x) = c)).card : ℤ) = quadraticChar F c * quadraticChar F b + 1 := by
        intro c hc
        have hfib : (Finset.univ.filter (fun x : F => Algebra.trace K F (b * (x * x)) = 1)).filter
            (fun x => b * (x * x) = c) = {x : F | x ^ 2 = c / b}.toFinset := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
            Set.mem_setOf_eq]
          constructor
          · rintro ⟨-, h⟩
            rw [eq_div_iff hb, ← h]; ring
          · intro h
            have : b * (x * x) = c := by rw [eq_div_iff hb] at h; rw [← h]; ring
            refine ⟨?_, this⟩
            rw [this]; simpa [hT] using hc
        rw [hfib, quadraticChar_card_sqrts h2]
        have hcb : c / b = (c * b) * (b⁻¹) ^ 2 := by field_simp
        rw [hcb, map_mul, quadraticChar_sq_one' (inv_ne_zero hb), mul_one, map_mul]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    · intro x hx
      simpa [hT] using hx

/-- If `a, b ≠ 0` give the same number of solutions of `Tr (a x²) = 1` and `Tr (b x²) = 1` then `a b` is
a square (odd characteristic). -/
theorem isSquare_mul_of_card_trace_eq [Fintype F] [DecidableEq F] [Finite K]
    (h2 : ringChar F ≠ 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Nat.card {x : F // Algebra.trace K F (a * (x * x)) = 1} =
      Nat.card {x : F // Algebra.trace K F (b * (x * x)) = 1}) : IsSquare (a * b) := by
  obtain ⟨S, hS, hN⟩ := card_trace_sq_eq (F := F) (K := K) h2
  have h1 := hN a ha
  have h3 := hN b hb
  rw [h] at h1
  have hS0 : S ≠ 0 := by rintro rfl; simp at hS
  have hχ : quadraticChar F a = quadraticChar F b := by
    have := h1.symm.trans h3
    have := add_left_cancel this
    exact mul_right_cancel₀ hS0 this
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha hb), map_mul, ← hχ, ← sq]
  exact quadraticChar_sq_one ha

/-- Polar form of the hyperbolic plane: `x₁ y₂ + x₂ y₁`. -/
theorem polar_hyp (x y : F × F) :
    QuadraticMap.polar (hypForm F) x y = x.1 * y.2 + x.2 * y.1 := by
  simp only [QuadraticMap.polar, hypForm, QuadraticMap.linMulLin_apply]
  simp; ring

/-- Evaluation of the hyperbolic plane: `(a, b) ↦ a * b`. -/
theorem hypForm_apply (x : F × F) : hypForm F x = x.1 * x.2 := by
  simp [hypForm, QuadraticMap.linMulLin_apply]

/-- The polar form of the hyperbolic plane is nondegenerate. -/
theorem hypForm_nondeg : (QuadraticMap.polarBilin (hypForm F)).Nondegenerate := by
  constructor
  · intro x hx
    have h1 := hx (0, 1)
    have h2 := hx (1, 0)
    simp only [QuadraticMap.polarBilin_apply_apply, polar_hyp] at h1 h2
    ext <;> simp_all
  · intro y hy
    have h1 := hy (0, 1)
    have h2 := hy (1, 0)
    simp only [QuadraticMap.polarBilin_apply_apply, polar_hyp] at h1 h2
    ext <;> simp_all

/-- A nondegenerate 2-dimensional quadratic space with a nonzero isotropic vector is isometric to the
hyperbolic plane. -/
theorem qiso_hyp_of_isotropic {W : Type*} [AddCommGroup W] [Module F W] [Module.Finite F W]
    (Q : QuadraticForm F W) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hd : Module.finrank F W = 2) {v : W} (hv : v ≠ 0) (hQv : Q v = 0) :
    QIso Q (hypForm F) := by
  have hQ' := hQ.1 v
  have : ∃ w, QuadraticMap.polar Q v w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (hQ' fun y => by simpa [QuadraticMap.polarBilin_apply_apply] using hcon y)
  obtain ⟨w, hw⟩ := this
  obtain ⟨w₁, hvw₁⟩ : ∃ w₁, QuadraticMap.polar Q v w₁ = 1 :=
    ⟨(QuadraticMap.polar Q v w)⁻¹ • w, by
      rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  have hvv : QuadraticMap.polar Q v v = 0 := by
    rw [QuadraticMap.polar_self, hQv]; simp
  obtain ⟨c, hc⟩ : ∃ c, c = Q w₁ := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = w₁ - c • v := ⟨_, rfl⟩
  have hvw' : QuadraticMap.polar Q v w' = 1 := by
    rw [hw', QuadraticMap.polar_sub_right, hvw₁, QuadraticMap.polar_smul_right Q c v v, hvv]
    simp
  have hQw' : Q w' = 0 := by
    have e1 : Q ((-c) • v) = 0 := by rw [QuadraticMap.map_smul, hQv, smul_zero]
    have e2 : QuadraticMap.polar Q w₁ ((-c) • v) = -c := by
      rw [QuadraticMap.polar_smul_right Q (-c) w₁ v, QuadraticMap.polar_comm Q w₁ v, hvw₁]
      simp
    rw [hw', sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add (⇑Q), e1, e2, ← hc]
    ring
  let f : F × F →ₗ[F] W :=
    (LinearMap.fst F F F).smulRight v + (LinearMap.snd F F F).smulRight w'
  have hf : ∀ p : F × F, f p = p.1 • v + p.2 • w' := fun p => by simp [f]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    rw [hf] at hab
    have h1 : QuadraticMap.polar Q v (a • v + b • w') = 0 := by simp only at hab; rw [hab]; simp
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right,
      hvv, hvw'] at h1
    simp at h1
    subst h1
    simp only [zero_smul, add_zero, smul_eq_zero, hv, or_false] at hab
    simp [hab]
  refine ⟨(LinearMap.linearEquivOfInjective f hinj (by simp [hd])).symm.symm, fun y => ?_⟩
  simp only [LinearEquiv.symm_symm, LinearMap.linearEquivOfInjective_apply, hf, hypForm_apply]
  rw [QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, QuadraticMap.map_smul, hQv, hQw',
    QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left, hvw']
  simp
  ring

/-- A nondegenerate quadratic space of dimension `1` has `2 ≠ 0` and a spanning vector `e` with `Q e ≠ 0`. -/
theorem dim1_data {W : Type*} [AddCommGroup W] [Module F W] [Module.Finite F W]
    (Q : QuadraticForm F W) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hd : Module.finrank F W = 1) :
    (2 : F) ≠ 0 ∧ ∃ e : W, (∀ w, ∃ c : F, c • e = w) ∧ Q e ≠ 0 := by
  obtain ⟨e, he⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank F W)
  have hs := (finrank_eq_one_iff_of_nonzero' e he).mp hd
  have h2Q : (2 : F) * Q e ≠ 0 := by
    intro h0
    refine he (hQ.1 e fun y => ?_)
    obtain ⟨c, rfl⟩ := hs y
    simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_self, h0]
  exact ⟨left_ne_zero_of_mul h2Q, e, hs, right_ne_zero_of_mul h2Q⟩

/-- If `e ≠ 0` spans `W`, then `c ↦ c • e` is a linear equivalence `F ≃ₗ[F] W`. -/
theorem exists_linearEquiv_dim1 {W : Type*} [AddCommGroup W] [Module F W] {e : W} (he : e ≠ 0)
    (hs : ∀ w, ∃ c : F, c • e = w) : ∃ φ : F ≃ₗ[F] W, ∀ c, φ c = c • e :=
  ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton F W e)
    ⟨smul_left_injective F he, fun w => hs w⟩, fun c => rfl⟩

/-- On a line `F e`, the number of `x` with `Tr (Q x) = 1` is the number of `c` with `Tr (Q e * c²) = 1`. -/
theorem card_trace_dim1 {W : Type*} [AddCommGroup W] [Module F W] (Q : QuadraticForm F W)
    {e : W} (φ : F ≃ₗ[F] W) (hφ : ∀ c, φ c = c • e) :
    Nat.card {x // Algebra.trace K F (Q x) = 1} =
      Nat.card {x : F // Algebra.trace K F (Q e * (x * x)) = 1} :=
  (Nat.card_congr (φ.toEquiv.subtypeEquiv (p := fun x : F => Algebra.trace K F (Q e * (x * x)) = 1)
    (q := fun y => Algebra.trace K F (Q y) = 1) (fun x => by
      show _ ↔ Algebra.trace K F (Q (φ x)) = 1
      rw [hφ, QuadraticMap.map_smul, smul_eq_mul, mul_comm]))).symm

/-- **Dimension 1.**  Nondegenerate 1-dimensional quadratic spaces over `F` with the same number of
vectors of trace-one value are isometric. -/
theorem qiso_dim1 [Finite F] [Finite K] {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module F W₁] [Module.Finite F W₁] [AddCommGroup W₂] [Module F W₂]
    [Module.Finite F W₂] (Q₁ : QuadraticForm F W₁) (Q₂ : QuadraticForm F W₂)
    (n₁ : (QuadraticMap.polarBilin Q₁).Nondegenerate)
    (n₂ : (QuadraticMap.polarBilin Q₂).Nondegenerate)
    (d₁ : Module.finrank F W₁ = 1) (d₂ : Module.finrank F W₂ = 1)
    (ht : Nat.card {x // Algebra.trace K F (Q₁ x) = 1} =
      Nat.card {x // Algebra.trace K F (Q₂ x) = 1}) : QIso Q₁ Q₂ := by
  classical
  haveI := Fintype.ofFinite F
  obtain ⟨h2, e₁, hs₁, ha⟩ := dim1_data Q₁ n₁ d₁
  obtain ⟨-, e₂, hs₂, hb⟩ := dim1_data Q₂ n₂ d₂
  have hch : ringChar F ≠ 2 := by
    intro h
    apply h2
    have := (ringChar.spec F 2).mpr (by rw [h])
    exact_mod_cast this
  have he₁ : e₁ ≠ 0 := fun h => ha (by simp [h])
  have he₂ : e₂ ≠ 0 := fun h => hb (by simp [h])
  obtain ⟨φ₁, hφ₁⟩ := exists_linearEquiv_dim1 he₁ hs₁
  obtain ⟨φ₂, hφ₂⟩ := exists_linearEquiv_dim1 he₂ hs₂
  rw [card_trace_dim1 (K := K) Q₁ φ₁ hφ₁, card_trace_dim1 (K := K) Q₂ φ₂ hφ₂] at ht
  obtain ⟨s, hs⟩ := isSquare_mul_of_card_trace_eq (K := K) hch ha hb ht
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ha hb (by simpa using hs)
  have ht0 : s / Q₁ e₁ ≠ 0 := div_ne_zero hs0 ha
  refine ⟨φ₂.symm.trans ((LinearEquiv.smulOfNeZero F F _ ht0).trans φ₁), fun y => ?_⟩
  obtain ⟨c, rfl⟩ := φ₂.surjective y
  have : (φ₂.symm.trans ((LinearEquiv.smulOfNeZero F F _ ht0).trans φ₁)) (φ₂ c) =
      ((s / Q₁ e₁) * c) • e₁ := by simp [hφ₁]
  rw [this, hφ₂, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  linear_combination (-(c * c)) * hs

/-- **Dimension 0.**  Any two quadratic forms on zero-dimensional spaces are isometric. -/
theorem qiso_dim0 {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module F W₁] [Module.Finite F W₁] [AddCommGroup W₂] [Module F W₂]
    [Module.Finite F W₂] (Q₁ : QuadraticForm F W₁) (Q₂ : QuadraticForm F W₂)
    (d₁ : Module.finrank F W₁ = 0) (d₂ : Module.finrank F W₂ = 0) : QIso Q₁ Q₂ := by
  haveI := Module.finrank_zero_iff.mp d₁
  haveI := Module.finrank_zero_iff.mp d₂
  refine ⟨LinearEquiv.ofFinrankEq W₂ W₁ (by omega), fun y => ?_⟩
  rw [Subsingleton.elim y 0]
  simp

/-- If two finite quadratic spaces have the same number of zeros and one has a nonzero isotropic vector
then so does the other (the zero sets have size `> 1`). -/
theorem exists_isotropic_of_card {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup W₂] [Module F W₂] [Finite W₁] [Finite W₂] {Q₁ : QuadraticForm F W₁}
    {Q₂ : QuadraticForm F W₂} (hz : Nat.card {x // Q₁ x = 0} = Nat.card {x // Q₂ x = 0})
    (h : ∃ v, v ≠ 0 ∧ Q₁ v = 0) : ∃ v, v ≠ 0 ∧ Q₂ v = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hQ⟩ := h
  have h1 : 1 < Nat.card {x // Q₁ x = 0} := by
    rw [Finite.one_lt_card_iff_nontrivial]
    exact ⟨⟨⟨v, hQ⟩, ⟨0, by simp⟩, fun h => hv (congrArg Subtype.val h)⟩⟩
  have h2 : Nat.card {x // Q₂ x = 0} ≤ 1 := by
    rw [Finite.card_le_one_iff_subsingleton]
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx : x.1 = 0 := by
      by_contra h
      exact hcon _ h x.2
    have hy : y.1 = 0 := by
      by_contra h
      exact hcon _ h y.2
    rw [hx, hy]
  omega

/-- **Dimension 2.**  Nondegenerate 2-dimensional quadratic spaces over a finite field with the same
number of zeros are isometric. -/
theorem qiso_dim2 [Finite F] {W₁ W₂ : Type u}
    [AddCommGroup W₁] [Module F W₁] [Module.Finite F W₁] [AddCommGroup W₂] [Module F W₂]
    [Module.Finite F W₂] (Q₁ : QuadraticForm F W₁) (Q₂ : QuadraticForm F W₂)
    (n₁ : (QuadraticMap.polarBilin Q₁).Nondegenerate)
    (n₂ : (QuadraticMap.polarBilin Q₂).Nondegenerate)
    (d₁ : Module.finrank F W₁ = 2) (d₂ : Module.finrank F W₂ = 2)
    (hz : Nat.card {x // Q₁ x = 0} = Nat.card {x // Q₂ x = 0}) : QIso Q₁ Q₂ := by
  haveI : Finite W₁ := Module.finite_of_finite F
  haveI : Finite W₂ := Module.finite_of_finite F
  by_cases hiso : ∃ v, v ≠ 0 ∧ Q₁ v = 0
  · obtain ⟨v, hv, hQv⟩ := hiso
    obtain ⟨u, hu, hQu⟩ := exists_isotropic_of_card hz ⟨v, hv, hQv⟩
    exact (qiso_hyp_of_isotropic Q₁ n₁ d₁ hv hQv).trans
      (qiso_hyp_of_isotropic Q₂ n₂ d₂ hu hQu).symm
  · have hiso2 : ¬∃ u, u ≠ 0 ∧ Q₂ u = 0 := fun h => hiso (exists_isotropic_of_card hz.symm h)
    have dH : Module.finrank F (F × F) = Module.finrank F W₁ := by simp [d₁]
    have h10 : ((1, 0) : F × F) ≠ 0 := by simp
    rcases quad_three n₁ n₂ hypForm_nondeg (by rw [d₁, d₂]) dH with
      ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
    · exact ⟨ψ, hψ⟩
    · exfalso
      have := hψ (1, 0)
      simp only [hypForm_apply, mul_zero] at this
      exact hiso ⟨ψ (1, 0), fun h => h10 (ψ.injective (by simpa using h)), this⟩
    · exfalso
      have := hψ (1, 0)
      simp only [hypForm_apply, mul_zero] at this
      exact hiso2 ⟨ψ (1, 0), fun h => h10 (ψ.injective (by simpa using h)), this⟩


/-- **Base case** of `quad_qiso_of_counts`: dimension `≤ 2`.  (Dim `0`: trivial.  Dim `1`: odd
characteristic, `Q = a x²`; the classes `a ∈ F*/F*²` are separated by the trace count because
`#{Tr c = 1}` is odd and `#{x : a x² = c} = 1 + χ(c/a)`.  Dim `2`: the zero count is `2q-1`
(hyperbolic) or `1` (anisotropic); use `quad_three` against a hyperbolic reference.) -/
theorem quad_qiso_of_counts_dim_le_two [Finite F] [Finite K] {W₁ W₂ : Type u}
    [AddCommGroup W₁] [Module F W₁] [Module.Finite F W₁] [AddCommGroup W₂] [Module F W₂]
    [Module.Finite F W₂] (Q₁ : QuadraticForm F W₁) (Q₂ : QuadraticForm F W₂)
    (n₁ : (QuadraticMap.polarBilin Q₁).Nondegenerate)
    (n₂ : (QuadraticMap.polarBilin Q₂).Nondegenerate)
    (hd : Module.finrank F W₁ = Module.finrank F W₂) (h2 : Module.finrank F W₁ ≤ 2)
    (hz : Nat.card {x // Q₁ x = 0} = Nat.card {x // Q₂ x = 0})
    (ht : Nat.card {x // Algebra.trace K F (Q₁ x) = 1} =
      Nat.card {x // Algebra.trace K F (Q₂ x) = 1}) : QIso Q₁ Q₂ := by
  have h3 : Module.finrank F W₁ = 0 ∨ Module.finrank F W₁ = 1 ∨ Module.finrank F W₁ = 2 := by omega
  rcases h3 with h | h | h
  · exact qiso_dim0 Q₁ Q₂ h (by omega)
  · exact qiso_dim1 (K := K) Q₁ Q₂ n₁ n₂ h (by omega) ht
  · exact qiso_dim2 Q₁ Q₂ n₁ n₂ h (by omega) hz

/-- Cancelling the hyperbolic planes: if `Q₁ ≅ H ⊥ QR₁`, `Q₂ ≅ H ⊥ QR₂` with `|R₁| = |R₂|` and
`Q₁, Q₂` have equally many values satisfying `φ`, then so do `QR₁, QR₂`. -/
theorem card_pred_eq_of_hypSum [Finite F] {W₁ W₂ R₁ R₂ : Type*} [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup W₂] [Module F W₂] [AddCommGroup R₁] [Module F R₁] [AddCommGroup R₂]
    [Module F R₂] [Finite R₁] [Finite R₂] {Q₁ : QuadraticForm F W₁} {Q₂ : QuadraticForm F W₂}
    {QR₁ : QuadraticForm F R₁} {QR₂ : QuadraticForm F R₂} (e₁ : QIso Q₁ (hypSum QR₁))
    (e₂ : QIso Q₂ (hypSum QR₂)) (hR : Nat.card R₁ = Nat.card R₂) (φ : F → Prop)
    (h : Nat.card {x // φ (Q₁ x)} = Nat.card {x // φ (Q₂ x)}) :
    Nat.card {r // φ (QR₁ r)} = Nat.card {r // φ (QR₂ r)} := by
  have c₁ := card_pred_hypSum QR₁ φ
  have c₂ := card_pred_hypSum QR₂ φ
  rw [← e₁.card_pred φ] at c₁
  rw [← e₂.card_pred φ, ← h, ← hR] at c₂
  have hq : 0 < Nat.card F := Nat.card_pos
  have : Nat.card F * (Nat.card R₁ * Nat.card {c // φ c} + Nat.card {r // φ (QR₁ r)}) =
      Nat.card F * (Nat.card R₁ * Nat.card {c // φ c} + Nat.card {r // φ (QR₂ r)}) :=
    c₁.symm.trans c₂
  have := Nat.eq_of_mul_eq_mul_left hq this
  omega

/-- Induction on the dimension: peel off hyperbolic planes. -/
theorem quad_qiso_of_counts [Finite F] [Finite K] (n : ℕ) :
    ∀ {W₁ W₂ : Type u} [AddCommGroup W₁] [Module F W₁] [Module.Finite F W₁] [AddCommGroup W₂]
      [Module F W₂] [Module.Finite F W₂] (Q₁ : QuadraticForm F W₁) (Q₂ : QuadraticForm F W₂),
      (QuadraticMap.polarBilin Q₁).Nondegenerate → (QuadraticMap.polarBilin Q₂).Nondegenerate →
      Module.finrank F W₁ = n → Module.finrank F W₂ = n →
      Nat.card {x // Q₁ x = 0} = Nat.card {x // Q₂ x = 0} →
      Nat.card {x // Algebra.trace K F (Q₁ x) = 1} =
        Nat.card {x // Algebra.trace K F (Q₂ x) = 1} → QIso Q₁ Q₂ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W₁ W₂ _ _ _ _ _ _ Q₁ Q₂ n₁ n₂ h₁ h₂ hz ht
    by_cases hn : n ≤ 2
    · exact quad_qiso_of_counts_dim_le_two (K := K) Q₁ Q₂ n₁ n₂ (h₁.trans h₂.symm) (by omega)
        hz ht
    · push Not at hn
      obtain ⟨R₁, _, _, _, QR₁, m₁, d₁, e₁⟩ := exists_hyp_split Q₁ n₁ (by omega)
      obtain ⟨R₂, _, _, _, QR₂, m₂, d₂, e₂⟩ := exists_hyp_split Q₂ n₂ (by omega)
      haveI := Module.finite_of_finite F (M := R₁)
      haveI := Module.finite_of_finite F (M := R₂)
      have hR : Nat.card R₁ = Nat.card R₂ := by
        rw [Module.natCard_eq_pow_finrank (K := F) (V := R₁),
          Module.natCard_eq_pow_finrank (K := F) (V := R₂)]
        congr 1
        omega
      have z := card_pred_eq_of_hypSum e₁ e₂ hR (fun c => c = 0) hz
      have t := card_pred_eq_of_hypSum e₁ e₂ hR (fun c => Algebra.trace K F c = 1) ht
      have := ih (n - 2) (by omega) QR₁ QR₂ m₁ m₂ (by omega) (by omega) z t
      exact e₁.trans (this.hypSum.trans e₂.symm)

/-- **Counting separation lemma.**  Let `F/K` be finite fields and `Q₁, Q₂` quadratic forms with
nondegenerate polar forms on `F`-spaces of the same dimension.  If they have the same number of
zeros and the same number of `x` with `Tr_{F/K} (Q x) = 1`, they are isometric. -/
theorem quad_class_counts_differ [Finite F] [Finite K] {W₁ W₂ : Type u}
    [AddCommGroup W₁] [Module F W₁] [Module.Finite F W₁] [AddCommGroup W₂] [Module F W₂]
    [Module.Finite F W₂] (Q₁ : QuadraticForm F W₁) (Q₂ : QuadraticForm F W₂)
    (n₁ : (QuadraticMap.polarBilin Q₁).Nondegenerate)
    (n₂ : (QuadraticMap.polarBilin Q₂).Nondegenerate)
    (hd : Module.finrank F W₁ = Module.finrank F W₂)
    (hz : Nat.card {x // Q₁ x = 0} = Nat.card {x // Q₂ x = 0})
    (ht : Nat.card {x // Algebra.trace K F (Q₁ x) = 1} =
      Nat.card {x // Algebra.trace K F (Q₂ x) = 1}) : QIso Q₁ Q₂ :=
  quad_qiso_of_counts (K := K) _ Q₁ Q₂ n₁ n₂ rfl hd.symm hz ht

end Counts

end Separation

section Trace

open RandomGeneration.FormsWitt

/-- Over a fixed finite-dimensional space, any `QuadEquiv`-invariant numerical invariant takes
at most two values on nondegenerate-polar quadratic forms. -/
theorem exists_two_of_invariant {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [Finite F] [FiniteDimensional F W] (φ : QuadraticForm F W → ℕ)
    (hφ : ∀ Q Q', QuadEquiv Q Q' → φ Q = φ Q') :
    ∃ z₀ z₁ : ℕ, ∀ Q : QuadraticForm F W, (QuadraticMap.polarBilin Q).Nondegenerate →
      φ Q = z₀ ∨ φ Q = z₁ := by
  by_cases hex : ∃ Q : QuadraticForm F W, (QuadraticMap.polarBilin Q).Nondegenerate
  · obtain ⟨Qa, ha⟩ := hex
    by_cases hall : ∀ Q : QuadraticForm F W, (QuadraticMap.polarBilin Q).Nondegenerate →
        QuadEquiv Qa Q
    · exact ⟨φ Qa, φ Qa, fun Q hQ => Or.inl (hφ _ _ (hall Q hQ)).symm⟩
    · push Not at hall
      obtain ⟨Qb, hb, hnb⟩ := hall
      refine ⟨φ Qa, φ Qb, fun Q hQ => ?_⟩
      rcases quadratic_two_classes ha hb hQ with h | h | h
      · exact absurd h hnb
      · exact Or.inl (hφ _ _ h).symm
      · exact Or.inr (hφ _ _ h).symm
  · exact ⟨0, 0, fun Q hQ => absurd ⟨Q, hQ⟩ hex⟩

/-- The pair (number of zeros, number of vectors with `Tr (Q x) = 1`). -/
noncomputable def zeroTraceCount (K : Type*) [Field K] {F W : Type*} [Field F] [Algebra K F]
    [AddCommGroup W] [Module F W] (Q : QuadraticForm F W) : ℕ :=
  Nat.pair (Nat.card {x // Q x = 0}) (Nat.card {x // Algebra.trace K F (Q x) = 1})

/-- The invariant `zeroTraceCount` is constant on isometry classes. -/
theorem zeroTraceCount_of_quadEquiv (K : Type*) [Field K] {F W : Type*} [Field F] [Algebra K F]
    [AddCommGroup W] [Module F W] {Q Q' : QuadraticForm F W} (h : QuadEquiv Q Q') :
    zeroTraceCount K Q = zeroTraceCount K Q' := by
  obtain ⟨g, hg⟩ := h
  unfold zeroTraceCount
  congr 1
  · exact card_zeros_eq_of_quadEquiv ⟨g, hg⟩
  · exact Nat.card_congr (g.toEquiv.subtypeEquiv (p := fun x => Algebra.trace K F (Q' x) = 1)
      (q := fun y => Algebra.trace K F (Q y) = 1) (fun x => by rw [hg]; rfl)).symm

/-- `zeroTraceCount` is invariant under transport along a `K`-algebra isomorphism of the base field. -/
theorem zeroTraceCount_twist (K : Type*) [Field K] {F F₁ : Type*} [Field F] [Field F₁]
    [Algebra K F] [Algebra K F₁] (f : F ≃ₐ[K] F₁) {W : Type*} [AddCommGroup W] [Module F W]
    [Module.Finite F W] (Q : QuadraticForm F W) :
    zeroTraceCount K (twistQuad f.toRingEquiv W Q) = zeroTraceCount K Q := by
  unfold zeroTraceCount
  congr 1
  · exact card_zeros_twist (f := f.toRingEquiv) Q
  · exact Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun x : TwSpace f.toRingEquiv W => Algebra.trace K F₁ (twistQuad f.toRingEquiv W Q x) = 1)
      (q := fun x : TwSpace f.toRingEquiv W => Algebra.trace K F (Q x.val) = 1) fun x => by
      rw [twistQuad_apply, show f.toRingEquiv (Q x.val) = f (Q x.val) from rfl,
        Algebra.trace_eq_of_algEquiv]) |>.trans (Nat.card_congr (Equiv.refl _))

/-- `zeroTraceCount` is invariant under precomposition with a linear equivalence. -/
theorem zeroTraceCount_comp_equiv (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F]
    {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (g : M ≃ₗ[F] N) (Q : QuadraticForm F N) :
    zeroTraceCount K (Q.comp (g : M →ₗ[F] N)) = zeroTraceCount K Q := by
  unfold zeroTraceCount
  congr 1
  · exact card_zeros_comp_equiv g Q
  · exact Nat.card_congr (g.toEquiv.subtypeEquiv (fun x => by simp [QuadraticMap.comp_apply]))

/-- **Zero counts and trace-one counts** of nondegenerate quadratic forms over an extension `F/K`
of finite fields of degree `d` on `F`-spaces of dimension `n` take at most two joint values. -/
theorem quad_zero_trace_two_values (K : Type) [Field K] [Finite K] (d n : ℕ) :
    ∃ z₀ z₁ : ℕ, ∀ (F : Type) [Field F] [Algebra K F] [Finite F] (W : Type) [AddCommGroup W]
      [Module F W] [Module.Finite F W], Module.finrank K F = d → Module.finrank F W = n →
      ∀ Q : QuadraticForm F W, (QuadraticMap.polarBilin Q).Nondegenerate →
        zeroTraceCount K Q = z₀ ∨ zeroTraceCount K Q = z₁ := by
  by_cases hd : d = 0
  · refine ⟨0, 0, fun F _ _ _ W _ _ _ hF => ?_⟩
    haveI : Module.Finite K F := Module.Finite.of_finite
    exact absurd hF (by rw [hd]; exact (Module.finrank_pos (R := K) (M := F)).ne')
  haveI : NeZero d := ⟨hd⟩
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let F₁ := FiniteField.Extension K (ringChar K) d
  obtain ⟨z₀, z₁, hz⟩ := exists_two_of_invariant (F := F₁) (W := Fin n → F₁)
    (zeroTraceCount K) fun Q Q' h => zeroTraceCount_of_quadEquiv K h
  refine ⟨z₀, z₁, fun F _ _ _ W _ _ _ hF hW Q hQ => ?_⟩
  let f : F ≃ₐ[K] F₁ := FiniteField.algEquivExtension K (ringChar K) d F hF
  haveI := finite_twSpace (f := f.toRingEquiv) (W := W)
  let g : TwSpace f.toRingEquiv W ≃ₗ[F₁] (Fin n → F₁) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_twSpace, hW]; simp)
  have h1 := twistQuad_nondeg (f := f.toRingEquiv) Q hQ
  have h2 := comp_equiv_nondeg g.symm (twistQuad f.toRingEquiv W Q) h1
  have h3 := zeroTraceCount_comp_equiv K g.symm (twistQuad f.toRingEquiv W Q)
  have h4 := zeroTraceCount_twist K f Q
  rcases hz _ h2 with h | h
  · exact Or.inl (by rw [← h4, ← h3]; exact h)
  · exact Or.inr (by rw [← h4, ← h3]; exact h)

end Trace

/-- **Counting lemma (class separation).**  Two quadratic forms `Q, Q'` over a finite field `F`
(an extension of the finite field `K`) with nondegenerate polar forms on the same space, with the
same number of zeros and the same number of vectors with `Tr_{F/K} Q = 1`, are isometric.
(Two classes by `quadratic_two_classes`; in even dimension the classes have different zero counts,
in odd dimension and odd characteristic different counts of `Tr Q = 1`, and in characteristic `2`
odd dimension cannot occur.) -/
theorem quadF_equiv_of_counts {K F W : Type} [Field K] [Finite K] [Field F] [Finite F]
    [Algebra K F] [AddCommGroup W] [Module F W] [Module.Finite F W] {Q Q' : QuadraticForm F W}
    (h : (QuadraticMap.polarBilin Q).Nondegenerate) (h' : (QuadraticMap.polarBilin Q').Nondegenerate)
    (hz : Nat.card {x // Q x = 0} = Nat.card {x // Q' x = 0})
    (h1 : Nat.card {x // Algebra.trace K F (Q x) = 1} =
      Nat.card {x // Algebra.trace K F (Q' x) = 1}) :
    QuadEquiv Q Q' := by
  obtain ⟨g, hg⟩ := quad_class_counts_differ (K := K) Q Q' h h' rfl hz h1
  exact ⟨g, fun x => (hg x).symm⟩

/-- Semilinear isometry from equal class counts (transport of `quadF_equiv_of_counts` along `ψ`). -/
theorem exists_quad_semilinear {K F₁ F₂ W₁ W₂ : Type} [Field K] [Finite K] [Field F₁] [Field F₂]
    [Algebra K F₁] [Algebra K F₂] [Finite F₁] [Finite F₂] [AddCommGroup W₁] [Module F₁ W₁]
    [Module.Finite F₁ W₁] [AddCommGroup W₂] [Module F₂ W₂] [Module.Finite F₂ W₂]
    (ψ : F₁ ≃ₐ[K] F₂) (QF₁ : QuadraticForm F₁ W₁) (QF₂ : QuadraticForm F₂ W₂)
    (n₁ : (QuadraticMap.polarBilin QF₁).Nondegenerate)
    (n₂ : (QuadraticMap.polarBilin QF₂).Nondegenerate)
    (hdim : Module.finrank F₁ W₁ = Module.finrank F₂ W₂)
    (hz : Nat.card {x // QF₁ x = 0} = Nat.card {x // QF₂ x = 0})
    (h1 : Nat.card {x // Algebra.trace K F₁ (QF₁ x) = 1} =
      Nat.card {x // Algebra.trace K F₂ (QF₂ x) = 1}) :
    ∃ φ : W₁ ≃+ W₂, (∀ (c : F₁) x, φ (c • x) = ψ c • φ x) ∧ ∀ x, QF₂ (φ x) = ψ (QF₁ x) := by
  let f : F₂ ≃+* F₁ := (ψ.symm : F₂ ≃ₐ[K] F₁).toRingEquiv
  haveI : Module.Finite F₁ (TwSpace f W₂) := finite_twSpace
  let T : QuadraticForm F₁ (TwSpace f W₂) := twistQuad f W₂ QF₂
  have hT : (QuadraticMap.polarBilin T).Nondegenerate := twistQuad_nondeg QF₂ n₂
  let e : W₁ ≃ₗ[F₁] TwSpace f W₂ :=
    LinearEquiv.ofFinrankEq _ _ (hdim.trans (finrank_twSpace (f := f) (W := W₂)).symm)
  let Q' : QuadraticForm F₁ W₁ := T.comp (e : W₁ →ₗ[F₁] TwSpace f W₂)
  have hQ' : (QuadraticMap.polarBilin Q').Nondegenerate := comp_equiv_nondeg e T hT
  have hQ'x : ∀ x, Q' x = T (e x) := fun x => by simp [Q', QuadraticMap.comp_apply]
  have hz' : Nat.card {x // QF₁ x = 0} = Nat.card {x // Q' x = 0} := by
    rw [hz, card_zeros_comp_equiv e T, card_zeros_twist (f := f) (W := W₂) QF₂]
  have htr : ∀ y : TwSpace f W₂, Algebra.trace K F₁ (T y) = Algebra.trace K F₂ (QF₂ y.val) := by
    intro y
    change Algebra.trace K F₁ (ψ.symm (QF₂ y.val)) = _
    exact Algebra.trace_eq_of_algEquiv ψ.symm _
  have h1' : Nat.card {x // Algebra.trace K F₁ (QF₁ x) = 1} =
      Nat.card {x // Algebra.trace K F₁ (Q' x) = 1} := by
    rw [h1]
    refine Nat.card_congr ?_
    refine Equiv.symm ?_
    refine (e.toEquiv.subtypeEquiv (p := fun x => Algebra.trace K F₁ (Q' x) = 1)
      (q := fun y => Algebra.trace K F₁ (T y) = 1) (fun x => by rw [hQ'x]; rfl)).trans ?_
    exact
      { toFun := fun y => ⟨y.1.val, by rw [← htr]; exact y.2⟩
        invFun := fun w => ⟨TwSpace.mk w.1, by rw [htr]; exact w.2⟩
        left_inv := fun y => rfl
        right_inv := fun w => rfl }
  obtain ⟨g, hg⟩ := quadF_equiv_of_counts (K := K) hQ' n₁ hz'.symm h1'.symm
  refine ⟨
    { toFun := fun x => (e (g x)).val
      invFun := fun y => g.symm (e.symm (TwSpace.mk y))
      left_inv := fun x => by
        show g.symm (e.symm (e (g x))) = x
        simp
      right_inv := fun y => by
        show e (g (g.symm (e.symm (TwSpace.mk y)))) = y
        simp
        rfl
      map_add' := fun x y => by simp }, fun c x => ?_, fun x => ?_⟩
  · simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, map_smul, TwSpace.val_smul]
    rfl
  · apply ψ.symm.injective
    simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, AlgEquiv.symm_apply_apply]
    rw [hg x, hQ'x]
    rfl

end NikolovSegal.MS.Forms
