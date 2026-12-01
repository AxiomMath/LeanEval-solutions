module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.ArithDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.DivisibleAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.PointsAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.SpreadGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Field

set_option maxSynthPendingDepth 3

/-!
# Geometric nodes for weak Mordell–Weil

For an abelian variety `A` over a field `K` of characteristic `0` and `Kb` an algebraic closure of
`K`:

* `D1` `pts_two_divisible`: `A(Kb)` is `2`-divisible (StacksDraft `SeparablyClosedDivisiblePoints`,
  after identifying `A(Kb) = A_{Kb}(Kb)`);
* `D2` `finite_pts_two_torsion`: `A[2](Kb)` is finite (StacksDraft `finite_torsionBy_of_isUnit`);
* `D3` `exists_finite_fixed`: every `Q ∈ A(Kb)` is fixed by `Gal(Kb/E)` for a finite `E/K`
  (limit argument / finite type);
* `D4` `fixed_eq_range`: `A(Kb)^{Gal} = A(K)` and `A(K) → A(Kb)` is injective (Galois descent for
  morphisms `Spec Kb → A`);
* `S*` `division_points_unramified`: **the geometric heart.**  For `K'/K` finite there is a model
  `R ⊆ K'` such that the field of definition of each half `Q` of a `K'`-rational point is
  unramified in codimension one over `R`.  Plan in `blueprint/B-MWweak.md` §3: spreading out of `A`
  to an abelian scheme `𝒜/Spec R` (S1), `[2]: 𝒜 → 𝒜` finite étale as `2 ∈ Rˣ` (S2), extension of
  `P ∈ A(K')` to `𝒜(R_p)` by the valuative criterion (S3), and the pullback of `[2]` along
  `Spec R_p ⟶ 𝒜` is finite étale with generic fibre containing `Q` (S4).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak

variable {K : Type u} [Field K] [CharZero K] (A : Over (Spec (.of K))) [GrpObj A]
  [IsCommMonObj A] [IsAbelianVariety K A] (Kb : Type u) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb]

/-- **(D1)** `A(Kb)` is `2`-divisible. -/
theorem pts_two_divisible (P : Pts A Kb) : ∃ Q : Pts A Kb, 2 • Q = P := by
  haveI : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  exact exists_two_nsmul_eq A Kb P

/-- **(D2)** The `2`-torsion of `A(Kb)` is finite. -/
theorem finite_pts_two_torsion : Finite {x : Pts A Kb // 2 • x = 0} := by
  haveI : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  exact finite_two_torsion_aux A Kb

/-- **(D3)** Every point of `A(Kb)` is defined over a finite subextension. -/
theorem exists_finite_fixed (Q : Pts A Kb) :
    ∃ E : IntermediateField K Kb, FiniteDimensional K E ∧ ∀ g ∈ E.fixingSubgroup, g • Q = Q := by
  haveI : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  exact exists_finite_fixed_aux A Kb Q

/-- **(D4a)** `A(K) → A(Kb)` is injective. -/
theorem pts_map_injective :
    Function.Injective (Pts.map (A := A) (Algebra.ofId K Kb)) := by
  intro P₁ P₂ h
  have h' := congrArg (fun y : Pts A Kb => (Additive.toMul y).left) h
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact left_eq_of_comp_eq A Kb P₁.toMul P₂.toMul h'

/-- **(D4b)** Galois descent: Galois-fixed points of `A(Kb)` come from `A(K)`. -/
theorem exists_pts_of_fixed (x : Pts A Kb) (hx : ∀ g : Kb ≃ₐ[K] Kb, g • x = x) :
    ∃ P : Pts A K, Pts.map (Algebra.ofId K Kb) P = x :=
  exists_pts_of_fixed_aux A Kb x hx

/-- The image of `A(K)` in `A(Kb)` is Galois-fixed. -/
theorem smul_pts_map (P : Pts A K) (g : Kb ≃ₐ[K] Kb) :
    g • Pts.map (Algebra.ofId K Kb) P = Pts.map (Algebra.ofId K Kb) P := by
  rw [galoisAction_smul_def, Pts.map_map]
  have : (g.toAlgHom).comp (Algebra.ofId K Kb) = Algebra.ofId K Kb := Subsingleton.elim _ _
  rw [this]

/-- **(S\*)** *Division points are unramified in codimension one over a model* (geometric heart of
weak Mordell–Weil).  `K` is a number field; for every finite `K'/K` inside `Kb` there is
a model `R ⊆ K'` such that for every `Q ∈ A(Kb)` with `2Q ∈ A(K')`, the field `K'(Q)`
(fixed field of the stabiliser of `Q` in `Gal(Kb/K')`) is unramified in codimension one over `R`. -/
theorem division_points_unramified [NumberField K]
    (K' : IntermediateField K Kb) [FiniteDimensional K K'] :
    ∃ R : Subalgebra ℤ K', ∃ _ : IsModel R, ∀ Q : Pts A Kb,
      (∃ P : Pts A K', Pts.map K'.val P = 2 • Q) →
        UnramifiedInCodimOne R (IntermediateField.fixedField (stabSub (A := A) Kb K' Q)) := by
  haveI : NumberField K' := NumberField.of_module_finite K K'
  obtain ⟨R₀, hR₀⟩ := exists_model (K' := K')
  obtain ⟨R₁, hR₁, -, -, 𝒜, g, c, ab, ⟨gf⟩⟩ := exists_abelianScheme_spread A R₀
  haveI : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  haveI : IsAlgClosure K' Kb :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) K'⟩
  haveI : IsGalois K' Kb := IsAlgClosure.isGalois K' Kb
  refine ⟨R₁, hR₁, ?_⟩
  rintro Q ⟨P, hP⟩ p hp hht
  exact Glue.core_unram A K' R₁ 𝒜 gf Q P hP p hht

end KLOS.MordellWeil.Weak

end
