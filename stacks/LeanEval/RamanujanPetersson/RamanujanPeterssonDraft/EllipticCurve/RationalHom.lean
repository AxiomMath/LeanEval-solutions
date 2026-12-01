module

public import Mathlib
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

set_option maxSynthPendingDepth 3

/-!
# Rational homomorphisms of point groups

For Weierstrass curves `W₁, W₂` over a field `k`, an additive map `φ : W₁(k) →+ W₂(k)` is
*rational* (`WeierstrassCurve.Affine.IsRationalHom`) if it is zero, or if off a finite set of
`x`-coordinates it is given by `(x, y) ↦ (nX(x, y) / dX(x, y), nY(x, y) / dY(x, y))` for
polynomials `nX, dX, nY, dY ∈ k[X][Y]`. This is the naive notion of a morphism used to transport
complex multiplication from `ℂ` to a residue field; over an algebraically closed field such a map is
the point map of an isogeny (`RamanujanPetersson.CM.exists_hom_pointMap_eq_of_isRationalHom`).

To build rational maps we use *rational functions off a finite set*
(`WeierstrassCurve.Affine.RatFunOn W B f`: `f x y = n(x, y) / d(x, y)` with `d(x, y) ≠ 0` for
every nonsingular point `(x, y)` with `x ∉ B`), which are closed under the field operations.

## Main results

* `RatFunOn.add`, `sub`, `mul`, `div`, `const`, `coordX`, `coordY`, `evalEval`, `mono`: closure properties.
* `IsRationalHom.of_ratFunOn`: rational coordinate functions give a rational map.
* `IsRationalHom.comp`: composition of rational maps is rational.
* `isRationalHom_addEquivVariableChange`, `isRationalHom_addEquivVariableChange_symm`: the point
  isomorphisms of a change of variables are rational.
-/

@[expose] public noncomputable section

open Polynomial

open scoped Polynomial.Bivariate

namespace WeierstrassCurve.Affine

variable {k : Type*} [Field k]

/-- `f` is a rational function on `W` away from the `x`-coordinates in `B`. -/
def RatFunOn (W : WeierstrassCurve.Affine k) (B : Set k) (f : k → k → k) : Prop :=
  ∃ n d : k[X][Y], ∀ x y, W.Nonsingular x y → x ∉ B →
    d.evalEval x y ≠ 0 ∧ f x y = n.evalEval x y / d.evalEval x y

namespace RatFunOn

variable {W : WeierstrassCurve.Affine k} {B B' : Set k} {f g : k → k → k}

theorem mono (h : RatFunOn W B f) (hB : B ⊆ B') : RatFunOn W B' f := by
  obtain ⟨n, d, h⟩ := h
  exact ⟨n, d, fun x y hxy hx ↦ h x y hxy (fun hx' ↦ hx (hB hx'))⟩

theorem const (c : k) : RatFunOn W B (fun _ _ ↦ c) :=
  ⟨CC c, 1, fun x y _ _ ↦ by simp⟩

theorem coordX : RatFunOn W B (fun x _ ↦ x) :=
  ⟨C X, 1, fun x y _ _ ↦ by simp [evalEval_C]⟩

theorem coordY : RatFunOn W B (fun _ y ↦ y) :=
  ⟨X, 1, fun x y _ _ ↦ by simp⟩

theorem add (hf : RatFunOn W B f) (hg : RatFunOn W B g) : RatFunOn W B (fun x y ↦ f x y + g x y) := by
  obtain ⟨n₁, d₁, h₁⟩ := hf
  obtain ⟨n₂, d₂, h₂⟩ := hg
  refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, fun x y hxy hx ↦ ?_⟩
  obtain ⟨hd₁, e₁⟩ := h₁ x y hxy hx
  obtain ⟨hd₂, e₂⟩ := h₂ x y hxy hx
  simp only [evalEval_add, evalEval_mul]
  refine ⟨mul_ne_zero hd₁ hd₂, ?_⟩
  rw [e₁, e₂]
  field_simp

theorem neg (hf : RatFunOn W B f) : RatFunOn W B (fun x y ↦ -f x y) := by
  obtain ⟨n, d, h⟩ := hf
  refine ⟨-n, d, fun x y hxy hx ↦ ?_⟩
  obtain ⟨hd, e⟩ := h x y hxy hx
  simp only [evalEval_neg]
  exact ⟨hd, by rw [e, neg_div]⟩

theorem sub (hf : RatFunOn W B f) (hg : RatFunOn W B g) : RatFunOn W B (fun x y ↦ f x y - g x y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : RatFunOn W B f) (hg : RatFunOn W B g) : RatFunOn W B (fun x y ↦ f x y * g x y) := by
  obtain ⟨n₁, d₁, h₁⟩ := hf
  obtain ⟨n₂, d₂, h₂⟩ := hg
  refine ⟨n₁ * n₂, d₁ * d₂, fun x y hxy hx ↦ ?_⟩
  obtain ⟨hd₁, e₁⟩ := h₁ x y hxy hx
  obtain ⟨hd₂, e₂⟩ := h₂ x y hxy hx
  simp only [evalEval_mul]
  exact ⟨mul_ne_zero hd₁ hd₂, by rw [e₁, e₂, div_mul_div_comm]⟩

/-- Division by a rational function without zeros off `B`. -/
theorem div (hf : RatFunOn W B f) (hg : RatFunOn W B g)
    (hg0 : ∀ x y, W.Nonsingular x y → x ∉ B → g x y ≠ 0) :
    RatFunOn W B (fun x y ↦ f x y / g x y) := by
  obtain ⟨n₁, d₁, h₁⟩ := hf
  obtain ⟨n₂, d₂, h₂⟩ := hg
  refine ⟨n₁ * d₂, d₁ * n₂, fun x y hxy hx ↦ ?_⟩
  obtain ⟨hd₁, e₁⟩ := h₁ x y hxy hx
  obtain ⟨hd₂, e₂⟩ := h₂ x y hxy hx
  have hn₂ : n₂.evalEval x y ≠ 0 := by
    intro h0
    apply hg0 x y hxy hx
    rw [e₂, h0, zero_div]
  simp only [evalEval_mul]
  refine ⟨mul_ne_zero hd₁ hn₂, ?_⟩
  rw [e₁, e₂]
  field_simp

theorem pow (hf : RatFunOn W B f) (n : ℕ) : RatFunOn W B (fun x y ↦ f x y ^ n) := by
  induction n with
  | zero => simpa using const (W := W) (B := B) (1 : k)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → k → k → k}
    (h : ∀ i ∈ s, RatFunOn W B (f i)) : RatFunOn W B (fun x y ↦ ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (W := W) (B := B) (0 : k)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Substituting rational functions into a polynomial. -/
theorem evalEval (p : k[X][Y]) (hf : RatFunOn W B f) (hg : RatFunOn W B g) :
    RatFunOn W B (fun x y ↦ p.evalEval (f x y) (g x y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [evalEval_add] using hp.add hq
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simpa only [map_add, evalEval_add] using ha.add hb
    | monomial m c =>
      convert ((const c).mul (hf.pow m)).mul (hg.pow n) using 1
      funext x y
      simp only [Polynomial.evalEval, eval_monomial, eval_mul, eval_pow, eval_C]

end RatFunOn

variable [DecidableEq k] {W₁ W₂ W₃ : WeierstrassCurve.Affine k}

/-- An additive map of point groups is *rational* if it is zero or, off finitely many
`x`-coordinates, given by quotients of polynomials in the coordinates. -/
def IsRationalHom (φ : W₁.Point →+ W₂.Point) : Prop :=
  φ = 0 ∨ ∃ (nX dX nY dY : k[X][Y]) (B : Set k), B.Finite ∧
    ∀ (x y : k) (h : W₁.Nonsingular x y), x ∉ B →
      dX.evalEval x y ≠ 0 ∧ dY.evalEval x y ≠ 0 ∧
        ∃ h' : W₂.Nonsingular (nX.evalEval x y / dX.evalEval x y)
            (nY.evalEval x y / dY.evalEval x y), φ (.some x y h) = .some _ _ h'

theorem isRationalHom_zero : IsRationalHom (0 : W₁.Point →+ W₂.Point) :=
  Or.inl rfl

/-- Rational coordinate functions off a finite set give a rational map. -/
theorem IsRationalHom.of_ratFunOn {φ : W₁.Point →+ W₂.Point} {B : Set k} (hB : B.Finite)
    {fX fY : k → k → k} (hX : RatFunOn W₁ B fX) (hY : RatFunOn W₁ B fY)
    (hφ : ∀ (x y : k) (h : W₁.Nonsingular x y), x ∉ B →
      ∃ h' : W₂.Nonsingular (fX x y) (fY x y), φ (.some x y h) = .some _ _ h') :
    IsRationalHom φ := by
  obtain ⟨nX, dX, hX⟩ := hX
  obtain ⟨nY, dY, hY⟩ := hY
  refine Or.inr ⟨nX, dX, nY, dY, B, hB, fun x y h hx ↦ ?_⟩
  obtain ⟨hdX, eX⟩ := hX x y h hx
  obtain ⟨hdY, eY⟩ := hY x y h hx
  refine ⟨hdX, hdY, ?_⟩
  have key : ∀ a b : k, fX x y = a → fY x y = b →
      ∃ h' : W₂.Nonsingular a b, φ (.some x y h) = .some _ _ h' := by
    rintro _ _ rfl rfl
    exact hφ x y h hx
  exact key _ _ eX eY

theorem isRationalHom_id : IsRationalHom (AddMonoidHom.id W₁.Point) :=
  IsRationalHom.of_ratFunOn (B := ∅) Set.finite_empty RatFunOn.coordX RatFunOn.coordY
    (fun x y h _ ↦ ⟨h, rfl⟩)

/-- For a homomorphism of groups with finite kernel, preimages of finite sets are finite. -/
theorem finite_preimage_of_finite_ker {G H : Type*} [AddGroup G] [AddGroup H] (φ : G →+ H)
    (hK : (φ ⁻¹' {0}).Finite) {T : Set H} (hT : T.Finite) : (φ ⁻¹' T).Finite := by
  classical
  refine (hT.biUnion fun Q _ ↦ (show Set.Finite (if h : ∃ P, φ P = Q
      then (fun K ↦ h.choose + K) '' (φ ⁻¹' {0}) else ∅) from ?_)).subset ?_
  · split_ifs
    · exact hK.image _
    · exact Set.finite_empty
  · intro P hP
    simp only [Set.mem_iUnion]
    refine ⟨φ P, hP, ?_⟩
    have h : ∃ P', φ P' = φ P := ⟨P, rfl⟩
    rw [dif_pos h]
    refine ⟨-h.choose + P, ?_, by simp⟩
    simp [h.choose_spec]

/-- Only finitely many nonzero points of a Weierstrass curve have a given `x`-coordinate. -/
theorem finite_points_xCoord (W : WeierstrassCurve.Affine k) (a : k) :
    {P : W.Point | P ≠ 0 ∧ Point.xCoord P = a}.Finite := by
  by_cases hne : {P : W.Point | P ≠ 0 ∧ Point.xCoord P = a}.Nonempty
  · obtain ⟨Q, hQ0, hQ⟩ := hne
    refine (Set.toFinite {Q, -Q}).subset ?_
    rintro P ⟨hP0, hP⟩
    have eP := Point.some_coords hP0
    have eQ := Point.some_coords hQ0
    rcases (Point.X_eq_iff (h₁ := Point.nonsingular_coords hP0)
      (h₂ := Point.nonsingular_coords hQ0)).1 (hP.trans hQ.symm) with h | h
    · exact Or.inl (eP.symm.trans (h.trans eQ))
    · exact Or.inr (eP.symm.trans (h.trans (congrArg Neg.neg eQ)))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- Only finitely many nonzero points have `x`-coordinate in a finite set. -/
theorem finite_points_xCoord_mem (W : WeierstrassCurve.Affine k) {B : Set k} (hB : B.Finite) :
    {P : W.Point | P ≠ 0 ∧ Point.xCoord P ∈ B}.Finite := by
  refine (hB.biUnion fun a _ ↦ finite_points_xCoord W a).subset ?_
  rintro P ⟨h0, hP⟩
  simp only [Set.mem_iUnion]
  exact ⟨_, hP, h0, rfl⟩

/-- **Composition of rational maps is rational.** Route: if `φ = 0` or `ψ = 0` the composite is
`0`. Otherwise `ker φ` is finite (a point `(x, y)` with `x ∉ B₁` is not sent to `0`), so the points
`P` with `φ P = 0` or `x(φ P) ∈ B₂` form a finite set (finitely many cosets of `ker φ` over a finite
set of points); off their `x`-coordinates and `B₁`, the composite is given by substituting the
rational coordinates of `φ` into those of `ψ` (`RatFunOn.evalEval`, `RatFunOn.div`). -/
theorem IsRationalHom.comp {φ : W₁.Point →+ W₂.Point} {ψ : W₂.Point →+ W₃.Point}
    (hφ : IsRationalHom φ) (hψ : IsRationalHom ψ) : IsRationalHom (ψ.comp φ) := by
  rcases hφ with rfl | ⟨nX, dX, nY, dY, B₁, hB₁, h₁⟩
  · rw [AddMonoidHom.comp_zero]; exact isRationalHom_zero
  rcases hψ with rfl | ⟨nX', dX', nY', dY', B₂, hB₂, h₂⟩
  · rw [AddMonoidHom.zero_comp]; exact isRationalHom_zero
  set fX : k → k → k := fun x y ↦ nX.evalEval x y / dX.evalEval x y with hfX
  set fY : k → k → k := fun x y ↦ nY.evalEval x y / dY.evalEval x y with hfY
  -- the kernel of `φ` is finite
  have hker : (φ ⁻¹' {0}).Finite := by
    refine ((finite_points_xCoord_mem W₁ hB₁).insert 0).subset ?_
    intro P hP
    by_cases h0 : P = 0
    · exact Or.inl h0
    · right
      refine ⟨h0, by_contra fun hx ↦ ?_⟩
      rcases P with _ | ⟨x, y, h⟩
      · exact h0 rfl
      · obtain ⟨_, _, h', e⟩ := h₁ x y h (by rwa [Point.xCoord_some] at hx)
        have : φ (.some x y h) = 0 := hP
        rw [e] at this
        exact absurd this (by simp [← Point.zero_def])
  set T : Set W₂.Point := {Q | Q ≠ 0 ∧ Point.xCoord Q ∈ B₂} with hT
  have hTfin : T.Finite := finite_points_xCoord_mem W₂ hB₂
  have hfin : (φ ⁻¹' T).Finite := finite_preimage_of_finite_ker φ hker hTfin
  set B : Set k := B₁ ∪ Point.xCoord '' (φ ⁻¹' T) with hB
  have hBfin : B.Finite := hB₁.union (hfin.image _)
  -- good points are mapped to good points
  have key : ∀ (x y : k) (h : W₁.Nonsingular x y), x ∉ B →
      dX.evalEval x y ≠ 0 ∧ dY.evalEval x y ≠ 0 ∧ ∃ h' : W₂.Nonsingular (fX x y) (fY x y),
        φ (.some x y h) = .some _ _ h' ∧ fX x y ∉ B₂ := by
    intro x y h hx
    have hx1 : x ∉ B₁ := fun m ↦ hx (Or.inl m)
    obtain ⟨hdX, hdY, h', e⟩ := h₁ x y h hx1
    refine ⟨hdX, hdY, h', e, fun hm ↦ hx (Or.inr ⟨.some x y h, ?_, Point.xCoord_some h⟩)⟩
    show φ (.some x y h) ∈ T
    rw [e]
    exact ⟨by simp [← Point.zero_def], by rwa [Point.xCoord_some]⟩
  have rX : RatFunOn W₁ B fX := ⟨nX, dX, fun x y h hx ↦ ⟨(key x y h hx).1, rfl⟩⟩
  have rY : RatFunOn W₁ B fY := ⟨nY, dY, fun x y h hx ↦ ⟨(key x y h hx).2.1, rfl⟩⟩
  have hnz : ∀ (x y : k) (h : W₁.Nonsingular x y), x ∉ B →
      dX'.evalEval (fX x y) (fY x y) ≠ 0 ∧ dY'.evalEval (fX x y) (fY x y) ≠ 0 := by
    intro x y h hx
    obtain ⟨_, _, h', _, hm⟩ := key x y h hx
    obtain ⟨a, b, _⟩ := h₂ _ _ h' hm
    exact ⟨a, b⟩
  refine IsRationalHom.of_ratFunOn hBfin
    (fX := fun x y ↦ nX'.evalEval (fX x y) (fY x y) / dX'.evalEval (fX x y) (fY x y))
    (fY := fun x y ↦ nY'.evalEval (fX x y) (fY x y) / dY'.evalEval (fX x y) (fY x y))
    ((RatFunOn.evalEval nX' rX rY).div (RatFunOn.evalEval dX' rX rY)
      (fun x y h hx ↦ (hnz x y h hx).1))
    ((RatFunOn.evalEval nY' rX rY).div (RatFunOn.evalEval dY' rX rY)
      (fun x y h hx ↦ (hnz x y h hx).2)) ?_
  intro x y h hx
  obtain ⟨_, _, h', e, hm⟩ := key x y h hx
  obtain ⟨_, _, h'', e'⟩ := h₂ _ _ h' hm
  refine ⟨h'', ?_⟩
  rw [AddMonoidHom.comp_apply, e, e']

/-- The point isomorphism `(C • W)(k) ≃+ W(k)` of a change of variables is rational
(`x = u² x' + r`, `y = u³ y' + u² s x' + t`). -/
theorem isRationalHom_addEquivVariableChange (W : WeierstrassCurve k) (C : VariableChange k) :
    IsRationalHom (W₁ := (C • W).toAffine) (W₂ := W.toAffine)
      (Point.addEquivVariableChange W C).toAddMonoidHom := by
  refine IsRationalHom.of_ratFunOn (B := ∅) Set.finite_empty
    (fX := fun x _ ↦ (C.u : k) ^ 2 * x + C.r)
    (fY := fun x y ↦ (C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t)
    (((RatFunOn.const _).mul RatFunOn.coordX).add (RatFunOn.const _))
    ((((RatFunOn.const _).mul RatFunOn.coordY).add
      ((RatFunOn.const _).mul RatFunOn.coordX)).add (RatFunOn.const _)) ?_
  intro x y h _
  exact ⟨(variableChange_nonsingular W C x y).mpr h, by simp⟩

theorem isRationalHom_addEquivVariableChange_symm (W : WeierstrassCurve k) (C : VariableChange k) :
    IsRationalHom (W₁ := W.toAffine) (W₂ := (C • W).toAffine)
      (Point.addEquivVariableChange W C).symm.toAddMonoidHom := by
  refine IsRationalHom.of_ratFunOn (B := ∅) Set.finite_empty
    (fX := fun x _ ↦ ((C⁻¹).u : k) ^ 2 * x + (C⁻¹).r)
    (fY := fun x y ↦ ((C⁻¹).u : k) ^ 3 * y + ((C⁻¹).u : k) ^ 2 * (C⁻¹).s * x + (C⁻¹).t)
    (((RatFunOn.const _).mul RatFunOn.coordX).add (RatFunOn.const _))
    ((((RatFunOn.const _).mul RatFunOn.coordY).add
      ((RatFunOn.const _).mul RatFunOn.coordX)).add (RatFunOn.const _)) ?_
  intro x y h _
  exact ⟨(variableChange_nonsingular (C • W) C⁻¹ x y).mpr ((inv_smul_smul C W).symm ▸ h),
    by simp⟩

end WeierstrassCurve.Affine
