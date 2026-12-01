module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Divisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Setup
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.ClassGroup
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.GenericPoint
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

set_option maxSynthPendingDepth 3

/-!
# Glue between `KLOS.Div` and the Stacks project divisor API

* `IsPrincipal` is closed under `0`, `+`, `-`, so `LinEquiv` is an equivalence relation.
* Principal divisors have finite support on a noetherian integral scheme.
* `KLOS.codimOneEquivPrimeDivisor : CodimOne X ≃ PrimeDivisor X`, and the compatibility of
  `KLOS.IsPrincipal` with `AlgebraicGeometry.principalDivisor` / `weilDivisorClassGroup`.
* `IsNormalScheme X ↔ IsNormal X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order KLOS.LeanEvalDefs

universe u

namespace KLOS

section Normal

theorem isNormal_of_isNormalScheme {X : Scheme.{u}} (hX : IsNormalScheme X) : IsNormal X :=
  ⟨fun x => (hX x).1, fun x => (hX x).2⟩

theorem isNormalScheme_of_isNormal (X : Scheme.{u}) [IsNormal X] : IsNormalScheme X :=
  fun x => ⟨inferInstance, IsNormal.stalk_normal x⟩

theorem isNormalScheme_iff {X : Scheme.{u}} : IsNormalScheme X ↔ IsNormal X :=
  ⟨isNormal_of_isNormalScheme, fun _ => isNormalScheme_of_isNormal X⟩

end Normal

section Principal

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem ord_one (x : X) : X.ord (1 : X.functionField) x = 0 := by
  have h := Scheme.ord_mul (x := x) (one_ne_zero (α := X.functionField))
    (one_ne_zero (α := X.functionField))
  rw [mul_one] at h
  omega

theorem ord_inv {f : X.functionField} (hf : f ≠ 0) (x : X) : X.ord f⁻¹ x = - X.ord f x := by
  have h := Scheme.ord_mul (x := x) hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ord_one] at h
  omega

theorem IsPrincipal.zero : IsPrincipal X (0 : Div X) :=
  ⟨1, one_ne_zero, fun x => by simpa using ord_one x.1⟩

theorem IsPrincipal.add {D D' : Div X} (h : IsPrincipal X D) (h' : IsPrincipal X D') :
    IsPrincipal X (D + D') := by
  obtain ⟨f, hf, hfD⟩ := h
  obtain ⟨g, hg, hgD⟩ := h'
  refine ⟨f * g, mul_ne_zero hf hg, fun x => ?_⟩
  rw [Scheme.ord_mul hf hg, hfD, hgD]
  rfl

theorem IsPrincipal.neg {D : Div X} (h : IsPrincipal X D) : IsPrincipal X (-D) := by
  obtain ⟨f, hf, hfD⟩ := h
  refine ⟨f⁻¹, inv_ne_zero hf, fun x => ?_⟩
  rw [ord_inv hf, hfD]
  rfl

theorem IsPrincipal.sub {D D' : Div X} (h : IsPrincipal X D) (h' : IsPrincipal X D') :
    IsPrincipal X (D - D') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem LinEquiv.refl (D : Div X) : LinEquiv X D D := by
  unfold LinEquiv
  rw [sub_self]
  exact IsPrincipal.zero

theorem LinEquiv.symm {D D' : Div X} (h : LinEquiv X D D') : LinEquiv X D' D := by
  unfold LinEquiv at *
  rw [← neg_sub]
  exact IsPrincipal.neg h

theorem LinEquiv.trans {D D' D'' : Div X} (h : LinEquiv X D D') (h' : LinEquiv X D' D'') :
    LinEquiv X D D'' := by
  unfold LinEquiv at *
  have := IsPrincipal.add h h'
  rwa [sub_add_sub_cancel] at this

theorem LinEquiv.equivalence : Equivalence (LinEquiv X) :=
  ⟨LinEquiv.refl, LinEquiv.symm, LinEquiv.trans⟩

theorem LinEquiv.add {D₁ D₂ E₁ E₂ : Div X} (h : LinEquiv X D₁ E₁) (h' : LinEquiv X D₂ E₂) :
    LinEquiv X (D₁ + D₂) (E₁ + E₂) := by
  unfold LinEquiv at *
  have := IsPrincipal.add h h'
  rwa [show D₁ - E₁ + (D₂ - E₂) = D₁ + D₂ - (E₁ + E₂) by abel] at this

end Principal

section Prime

variable (X : Scheme.{u})

/-- Codimension-one points are the same as prime divisors (StacksDraft's
`AlgebraicGeometry.PrimeDivisor`). -/
def codimOneEquivPrimeDivisor : CodimOne X ≃ PrimeDivisor X where
  toFun x := PrimeDivisor.ofCoheightOne x.1 x.2
  invFun Z := ⟨Z.genericPoint, Z.coheight_genericPoint⟩
  left_inv x := Subtype.ext (PrimeDivisor.genericPoint_ofCoheightOne x.1 x.2)
  right_inv Z := PrimeDivisor.genericPoint_injective (PrimeDivisor.genericPoint_ofCoheightOne _ _)

variable {X}

@[simp]
theorem codimOneEquivPrimeDivisor_symm_apply (Z : PrimeDivisor X) :
    ((codimOneEquivPrimeDivisor X).symm Z).1 = Z.genericPoint := rfl

@[simp]
theorem genericPoint_codimOneEquivPrimeDivisor (x : CodimOne X) :
    (codimOneEquivPrimeDivisor X x).genericPoint = x.1 :=
  PrimeDivisor.genericPoint_ofCoheightOne x.1 x.2

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- A divisor on the codimension-one points, transported to the prime divisors. -/
def Div.toPrimeDivisors (D : Div X) : PrimeDivisor X → ℤ := D ∘ (codimOneEquivPrimeDivisor X).symm

/-- Compatibility of `IsPrincipal` with StacksDraft's `principalDivisor`. -/
theorem isPrincipal_iff_exists_principalDivisor (D : Div X) :
    IsPrincipal X D ↔ ∃ f : (Stacks.Chow.rationalFunctions X)ˣ, ∀ Z : PrimeDivisor X,
      D ((codimOneEquivPrimeDivisor X).symm Z) = (principalDivisor X f).val Z := by
  constructor
  · rintro ⟨f, hf, hfD⟩
    refine ⟨Units.mk0 ((Stacks.Chow.rationalFunctionsEquivFunctionField X).val.symm f) (by simpa using hf), fun Z => ?_⟩
    rw [principalDivisor_apply]
    simp only [Units.val_mk0, RingEquiv.apply_symm_apply]
    have := hfD ((codimOneEquivPrimeDivisor X).symm Z)
    rw [codimOneEquivPrimeDivisor_symm_apply] at this
    exact this.symm
  · rintro ⟨u, hu⟩
    refine ⟨(Stacks.Chow.rationalFunctionsEquivFunctionField X).val u.val, (u.isUnit.map (Stacks.Chow.rationalFunctionsEquivFunctionField X).val.toRingHom).ne_zero, fun x => ?_⟩
    have := hu (codimOneEquivPrimeDivisor X x)
    rw [Equiv.symm_apply_apply, principalDivisor_apply, genericPoint_codimOneEquivPrimeDivisor]
      at this
    exact this.symm

/-- Principal divisors (in the sense of `KLOS`) are exactly the Weil divisors of StacksDraft
that are trivial in `weilDivisorClassGroup`: a divisor `D` with `D ∘ (codimOneEquivPrimeDivisor X).symm`
a Weil divisor is principal iff its class in the Weil divisor class group is zero. -/
theorem isPrincipal_iff_class_eq_zero (D : WeilDivisor X) :
    IsPrincipal X (D.val ∘ codimOneEquivPrimeDivisor X) ↔
      (D : weilDivisorClassGroup X) = 0 := by
  rw [mk_eq_zero_iff, isPrincipal_iff_exists_principalDivisor]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact exists_congr fun f => by
    rw [Subtype.ext_iff]
    exact ⟨fun h => funext fun Z => (h Z).symm, fun h Z => (congrFun h Z).symm⟩

/-- A principal divisor has finite support when the scheme is quasi-compact. -/
theorem IsPrincipal.finite_support [CompactSpace X] {D : Div X} (h : IsPrincipal X D) :
    {x : CodimOne X | D x ≠ 0}.Finite := by
  obtain ⟨f, -, hfD⟩ := h
  have hloc := ord_mem_weilDivisor X f
  have hfin := hloc.finite_nonempty_of_compact
  have hinj : Function.Injective (codimOneEquivPrimeDivisor X) := (codimOneEquivPrimeDivisor X).injective
  refine (hfin.image (codimOneEquivPrimeDivisor X).symm).subset ?_
  intro x hx
  refine ⟨codimOneEquivPrimeDivisor X x, ?_, by simp⟩
  have hx' : X.ord f x.1 ≠ 0 := by rw [hfD]; exact hx
  simp only [Set.mem_setOf_eq, genericPoint_codimOneEquivPrimeDivisor, hx', if_false]
  refine ⟨_, subset_closure rfl⟩

end Prime

end KLOS

end
