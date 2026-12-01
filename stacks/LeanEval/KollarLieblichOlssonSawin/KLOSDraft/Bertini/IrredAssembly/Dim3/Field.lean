module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import StacksCore.FieldTheory.AlgebraicClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Fields

set_option maxSynthPendingDepth 3

/-!
# Pencil fields: `k(τ)` is algebraically closed in a finitely generated field (dim3, step F)

`Jouanolou.exists_pencil_algebraicClosure_eq_bot` (node N2) needs `F` finite over `k(x,y)`.
For a finitely generated field `F/k` of any transcendence degree we apply it to the relative
algebraic closure `F₀` of `k(x,y)` in `F` (which is finite over `k(x,y)`: book 10.1.14 without
Stein factorisation) and transfer back: every element of `F` algebraic over `k(τ)` lies in `F₀`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Bertini.Dim3

variable {k : Type u} [Field k]

section Helpers
variable {F : Type u} [Field F] [Algebra k F]

/-- Algebraic independence transfers to the relative algebraic closure. -/
theorem alg_indep_sub (x y : F) (hxy : AlgebraicIndependent k ![x, y])
    (hx : x ∈ algebraicClosure (IntermediateField.adjoin k {x, y}) F)
    (hy : y ∈ algebraicClosure (IntermediateField.adjoin k {x, y}) F) :
    AlgebraicIndependent k ![(⟨x, hx⟩ : algebraicClosure (IntermediateField.adjoin k {x, y}) F),
      ⟨y, hy⟩] := by
  haveI : IsScalarTower k (algebraicClosure (IntermediateField.adjoin k {x, y}) F) F :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k (algebraicClosure (IntermediateField.adjoin k {x, y}) F) F) ?_
  convert hxy using 1
  ext i; fin_cases i <;> rfl

/-- Finiteness over `k(x,y)` transfers to the adjoin of the coerced elements. -/
theorem finite_sub (x y : F)
    (hfin : FiniteDimensional (IntermediateField.adjoin k {x, y})
      (algebraicClosure (IntermediateField.adjoin k {x, y}) F))
    (hx : x ∈ algebraicClosure (IntermediateField.adjoin k {x, y}) F)
    (hy : y ∈ algebraicClosure (IntermediateField.adjoin k {x, y}) F) :
    FiniteDimensional (IntermediateField.adjoin k
      {(⟨x, hx⟩ : algebraicClosure (IntermediateField.adjoin k {x, y}) F), ⟨y, hy⟩})
      (algebraicClosure (IntermediateField.adjoin k {x, y}) F) := by
  set E := IntermediateField.adjoin k {x, y} with hE
  set F0 := algebraicClosure E F
  set E0 := IntermediateField.adjoin k {(⟨x, hx⟩ : F0), ⟨y, hy⟩}
  -- E → E0
  have hmem : ∀ e : E, algebraMap E F0 e ∈ E0 := by
    intro e
    haveI : IsScalarTower k F0 F := IsScalarTower.of_algebraMap_eq fun a => rfl
    let V : F0 →ₐ[k] F := IsScalarTower.toAlgHom k F0 F
    have hset : V '' {(⟨x, hx⟩ : F0), ⟨y, hy⟩} = {x, y} := by
      simp [V, Set.image_pair]
    have hmap : E0.map V = E :=
      (IntermediateField.adjoin_map k _ V).trans (congrArg (IntermediateField.adjoin k) hset)
    have : (e : F) ∈ E0.map V := by rw [hmap]; exact e.2
    obtain ⟨e0, he0, he0'⟩ := this
    have : e0 = algebraMap E F0 e := Subtype.ext he0'
    exact this ▸ he0
  let φ : E →+* E0 := (algebraMap E F0).codRestrict E0.toSubfield hmem
  letI : Algebra E E0 := φ.toAlgebra
  haveI : IsScalarTower E E0 F0 := IsScalarTower.of_algebraMap_eq fun e => rfl
  exact Module.Finite.of_restrictScalars_finite E E0 F0

/-- If `τ` lies in `E` then the image of `RatFunc k` lies in `E`. -/
theorem ratFunc_image_mem [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    (E : IntermediateField k F) (hX : algebraMap (RatFunc k) F RatFunc.X ∈ E) (r : RatFunc k) :
    algebraMap (RatFunc k) F r ∈ E := by
  set τ := algebraMap (RatFunc k) F RatFunc.X with hτ
  have hp : ∀ p : Polynomial k, algebraMap (RatFunc k) F (algebraMap (Polynomial k) (RatFunc k) p) ∈ E := by
    intro p
    have : algebraMap (RatFunc k) F (algebraMap (Polynomial k) (RatFunc k) p) = Polynomial.aeval τ p := by
      have h : ((IsScalarTower.toAlgHom k (RatFunc k) F).comp (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k))) p = Polynomial.aeval τ p := by
        refine congrArg (fun f : Polynomial k →ₐ[k] F => f p) (Polynomial.algHom_ext ?_)
        simp [hτ]
      exact h
    rw [this]
    have h2 : Algebra.adjoin k {τ} ≤ E.toSubalgebra := Algebra.adjoin_le (by simpa using hX)
    refine h2 ?_
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p, rfl⟩
  induction r using RatFunc.induction_on' with
  | _ p q hq =>
    rw [RatFunc.mk_eq_div, map_div₀]
    exact E.div_mem (hp p) (hp q)

end Helpers

/-- The relative algebraic closure of `k(x,y)` in a finitely generated field `F/k` is finite over
`k(x,y)`, for `x, y` algebraically independent. -/
theorem finiteDimensional_algebraicClosure_adjoin {F : Type u} [Field F] [Algebra k F]
    (hfg : ∃ s : Finset F, IntermediateField.adjoin k (s : Set F) = ⊤)
    (x y : F) (hxy : AlgebraicIndependent k ![x, y]) :
    FiniteDimensional (IntermediateField.adjoin k {x, y})
      (algebraicClosure (IntermediateField.adjoin k {x, y}) F) := by
  obtain ⟨s, hs⟩ := hfg
  have h1 : Algebra.EssFiniteType k (⊤ : IntermediateField k F) := by
    rw [IntermediateField.essFiniteType_iff, ← hs]; exact IntermediateField.fg_adjoin_finset s
  have h2 : Algebra.EssFiniteType k F := Algebra.EssFiniteType.of_surjective (IntermediateField.topEquiv (F := k) (E := F)).toAlgHom (IntermediateField.topEquiv (F := k) (E := F)).surjective
  have h3 : Algebra.EssFiniteType (IntermediateField.adjoin k {x, y}) F := Algebra.EssFiniteType.of_comp k _ F
  exact finiteDimensional_algebraicClosure_of_essFiniteType _ F


/-- **Dim3-F.** For `F/k` finitely generated (`k` algebraically closed of characteristic `0`),
`x, y ∈ F` algebraically independent: for `(a,b)` off a proper closed subset, the slope
`τ = (y-b)/(x-a)` has `k(τ)` algebraically closed in `F`. -/
theorem exists_pencil_algebraicClosure_eq_bot_of_fg [IsAlgClosed k] [CharZero k]
    {F : Type u} [Field F] [Algebra k F]
    (hfg : ∃ s : Finset F, IntermediateField.adjoin k (s : Set F) = ⊤)
    (x y : F) (hxy : AlgebraicIndependent k ![x, y]) :
    ∃ d : MvPolynomial (Fin 2) k, d ≠ 0 ∧ ∀ a b : k, MvPolynomial.eval ![a, b] d ≠ 0 →
      ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F],
        algebraMap (RatFunc k) F RatFunc.X * (x - algebraMap k F a) = y - algebraMap k F b →
        algebraicClosure (RatFunc k) F = ⊥ := by
  set E := IntermediateField.adjoin k {x, y} with hE
  have hxE : x ∈ E := IntermediateField.subset_adjoin k _ (by simp)
  have hyE : y ∈ E := IntermediateField.subset_adjoin k _ (by simp)
  have hx0 : x ∈ algebraicClosure E F :=
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (R := E) (⟨x, hxE⟩ : E))
  have hy0 : y ∈ algebraicClosure E F :=
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (R := E) (⟨y, hyE⟩ : E))
  haveI h1 := finiteDimensional_algebraicClosure_adjoin hfg x y hxy
  haveI := finite_sub x y h1 hx0 hy0
  obtain ⟨d, hd0, hd⟩ := Jouanolou.exists_pencil_algebraicClosure_eq_bot
    (k := k) (F := algebraicClosure E F) ⟨x, hx0⟩ ⟨y, hy0⟩ (alg_indep_sub x y hxy hx0 hy0)
  refine ⟨d, hd0, fun a b hab inst1 inst2 heq => ?_⟩
  have hxt : Transcendental k x := hxy.transcendental 0
  have hxa : x - algebraMap k F a ≠ 0 := by
    intro h
    exact hxt (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  have hτE : algebraMap (RatFunc k) F RatFunc.X ∈ E := by
    rw [eq_div_of_mul_eq hxa heq]
    exact E.div_mem (E.sub_mem hyE (E.algebraMap_mem b)) (E.sub_mem hxE (E.algebraMap_mem a))
  have hr := ratFunc_image_mem E hτE
  let ψE : RatFunc k →+* E := (algebraMap (RatFunc k) F).codRestrict E.toSubfield hr
  letI : Algebra (RatFunc k) E := ψE.toAlgebra
  haveI : IsScalarTower (RatFunc k) E F := IsScalarTower.of_algebraMap_eq fun r => rfl
  letI : Algebra (RatFunc k) (algebraicClosure E F) :=
    ((algebraMap E (algebraicClosure E F)).comp ψE).toAlgebra
  haveI : IsScalarTower (RatFunc k) (algebraicClosure E F) F :=
    IsScalarTower.of_algebraMap_eq fun r => rfl
  haveI : IsScalarTower k (RatFunc k) (algebraicClosure E F) :=
    IsScalarTower.of_algebraMap_eq fun a' => Subtype.ext
      (IsScalarTower.algebraMap_apply k (RatFunc k) F a')
  have heq0 : algebraMap (RatFunc k) (algebraicClosure E F) RatFunc.X *
      ((⟨x, hx0⟩ : algebraicClosure E F) - algebraMap k (algebraicClosure E F) a) =
      (⟨y, hy0⟩ : algebraicClosure E F) - algebraMap k (algebraicClosure E F) b :=
    Subtype.ext heq
  have hbot := hd a b hab heq0
  rw [eq_bot_iff]
  intro z hz
  have hz' : IsAlgebraic (RatFunc k) z := mem_algebraicClosure_iff.1 hz
  have zE : IsAlgebraic E z := hz'.extendScalars (RingHom.injective ψE)
  have hz0 : z ∈ algebraicClosure E F := mem_algebraicClosure_iff.2 zE
  have h4 : (⟨z, hz0⟩ : algebraicClosure E F) ∈ algebraicClosure (RatFunc k) (algebraicClosure E F) := by
    rw [mem_algebraicClosure_iff]
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (RatFunc k) (algebraicClosure E F) F)
      Subtype.val_injective).1 hz'
  rw [hbot] at h4
  obtain ⟨r, hr'⟩ := IntermediateField.mem_bot.1 h4
  exact IntermediateField.mem_bot.2 ⟨r, congrArg Subtype.val hr'⟩


end KLOS.Bertini.Dim3

end
