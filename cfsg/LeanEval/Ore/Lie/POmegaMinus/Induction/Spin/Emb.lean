module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Block
public import CFSG.ClassicalGroups.Orthogonal.Matrix
public import CFSG.ClassicalGroups.Orthogonal.Models
public import CFSG.ClassicalGroups.Orthogonal.Derived
public import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal

/-!
# The block embedding on corpus orthogonal groups, and its action on reflections
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal

variable {m : ℕ} {K : Type} [Field K] {b c : K}

/-- the corpus quadratic form of `Ω⁻_{2m+2}` on `Idx m → K` -/
@[expose] noncomputable abbrev qs (m : ℕ) (K : Type) [Field K] (b c : K) : QuadraticForm K (Idx m → K) :=
  CFSG.LieType.Universal.Spin.quadMinus (m + 1) K b c

theorem qs_apply (v : Idx m → K) : qs m K b c v = Q m K b c v :=
  (CFSG.LieType.Universal.Spin.quadMinus_apply _ _ _ _ _).trans rfl

theorem qs_polar (x y : Idx m → K) :
    QuadraticMap.polar (qs m K b c) x y = Q m K b c (x + y) - Q m K b c x - Q m K b c y := by
  simp only [QuadraticMap.polar, qs_apply]

namespace BlockData

variable (D : BlockData m K b c)

/-- the embedding on linear isometry equivalences -/
@[expose] noncomputable def embO : orthogonalGroup (qs m K b c) →* orthogonalGroup (qs (m + 1) K b c) :=
  (((toLinEquiv (Idx (m + 1)) K).toMonoidHom.comp ((Units.map D.B).comp
    (toLinEquiv (Idx m) K).symm.toMonoidHom)).comp (orthogonalGroup (qs m K b c)).subtype).codRestrict
    (orthogonalGroup (qs (m + 1) K b c)) (fun g => by
      rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
      intro v
      have hg := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.1 g.2
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, toLinEquiv_apply,
        qs_apply]
      apply D.Q_B
      intro w
      have := hg w
      rw [qs_apply, qs_apply] at this
      have e : (((toLinEquiv (Idx m) K).symm (g : (Idx m → K) ≃ₗ[K] (Idx m → K)) :
          Matrix.GeneralLinearGroup (Idx m) K) : Matrix (Idx m) (Idx m) K) *ᵥ w =
          (g : (Idx m → K) ≃ₗ[K] (Idx m → K)) w := by
        rw [← toLinEquiv_apply]; simp
      rw [e]; exact this)

theorem embO_apply (g : orthogonalGroup (qs m K b c)) (v : Idx (m + 1) → K) :
    (D.embO g : (Idx (m + 1) → K) ≃ₗ[K] (Idx (m + 1) → K)) v =
      v + D.ext ((g : (Idx m → K) ≃ₗ[K] (Idx m → K)) (D.res v) - D.res v) := by
  simp only [embO, MonoidHom.codRestrict_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Subgroup.coe_subtype, toLinEquiv_apply]
  show D.B (((toLinEquiv (Idx m) K).symm (g : (Idx m → K) ≃ₗ[K] (Idx m → K)) :
    Matrix.GeneralLinearGroup (Idx m) K) : Matrix (Idx m) (Idx m) K) *ᵥ v = _
  rw [D.B_eq]
  have e : ∀ w, (((toLinEquiv (Idx m) K).symm (g : (Idx m → K) ≃ₗ[K] (Idx m → K)) :
          Matrix.GeneralLinearGroup (Idx m) K) : Matrix (Idx m) (Idx m) K) *ᵥ w =
          (g : (Idx m → K) ≃ₗ[K] (Idx m → K)) w := fun w => by
    rw [← toLinEquiv_apply]; simp
  rw [e]

theorem polar_ext (u : Idx m → K) (v : Idx (m + 1) → K) :
    QuadraticMap.polar (qs (m + 1) K b c) (D.ext u) v = QuadraticMap.polar (qs m K b c) u (D.res v) := by
  rw [qs_polar, qs_polar]
  rw [D.hQ (D.ext u + v), D.hQ (D.ext u), D.hQ v]
  have h1 : (fun x => (D.ext u + v) (D.s (.inl x))) = u + D.res v := by
    funext x; simp [ext, res]
  have h2 : (fun x => D.ext u (D.s (.inl x))) = u := D.res_ext u
  rw [h1, h2]
  simp only [Pi.add_apply, D.ext_inr, zero_add]
  have h3 : (fun x => v (D.s (.inl x))) = D.res v := rfl
  rw [h3]
  ring

theorem embO_reflection (u : Idx m → K) [Invertible (qs m K b c u)]
    [Invertible (qs (m + 1) K b c (D.ext u))] :
    D.embO (reflectionOrthogonal (qs m K b c) u) = reflectionOrthogonal (qs (m + 1) K b c) (D.ext u) := by
  have hq : qs (m + 1) K b c (D.ext u) = qs m K b c u := by
    rw [qs_apply, qs_apply]; exact D.Q_ext u
  have hu : qs m K b c u ≠ 0 := (isUnit_of_invertible _).ne_zero
  have hu' : qs (m + 1) K b c (D.ext u) ≠ 0 := (isUnit_of_invertible _).ne_zero
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [D.embO_apply, coe_reflectionOrthogonal, coe_reflectionOrthogonal, ← reflect_eq_reflection,
    ← reflect_eq_reflection, reflect_apply hu', reflect_apply hu, D.polar_ext, hq]
  rw [sub_sub_cancel_left, D.ext_neg, D.ext_smul, ← sub_eq_add_neg]

end BlockData

end CFSG.LeanEval.Ore.OmegaMinus
