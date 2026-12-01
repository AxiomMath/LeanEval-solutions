module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Class numbers: conjugacy via compatible orthogonal charts

Blueprint node: step C (counting), items 1 and 3 of `BLUEPRINT-ClassNumber.md` ("equal types imply
conjugate").  Main result: `exists_isometry_of_charts`, which assembles a global isometry
intertwining `g` and `h` from orthogonal charts with equal Gram matrices and equal matrices of
`g`, `h`; supporting lemmas `chartsSum_bijective`, `chartsSum_apply`, `chartsSum_form`.

Reference: G. E. Wall, J. Austral. Math. Soc. 3 (1963); input to Nikolov–Segal,
Ann. of Math. 165 (2007), arXiv:1102.3037.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.ClassNum

open DirectSum

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {σ : F →+* F}

/-- Injective charts with internally direct ranges combine to a bijection from the direct sum of
the coordinate spaces onto `V`. -/
theorem chartsSum_bijective {s : ℕ} {d : Fin s → ℕ}
    (e : ∀ i, (Fin (d i) → F) →ₗ[F] V) (he : ∀ i, Function.Injective (e i))
    (hint : DirectSum.IsInternal (fun i => LinearMap.range (e i))) :
    Function.Bijective (DirectSum.toModule F (Fin s) V e) := by
  have hcomp : (DirectSum.coeLinearMap (fun i => LinearMap.range (e i))) ∘ₗ
      (DirectSum.lmap (fun i => (e i).rangeRestrict)) = DirectSum.toModule F (Fin s) V e := by
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp [DirectSum.lmap_lof]
  rw [← hcomp]
  refine hint.comp ?_
  constructor
  · exact (DirectSum.lmap_injective _).2 (fun i => by
      intro x y h
      exact he i (by simpa using congrArg Subtype.val h))
  · exact (DirectSum.lmap_surjective _).2 (fun i => LinearMap.surjective_rangeRestrict _)

/-- The combined chart map sends `a` to `∑ i, e i (a i)`. -/
theorem chartsSum_apply {s : ℕ} {d : Fin s → ℕ}
    (e : ∀ i, (Fin (d i) → F) →ₗ[F] V) (a : ⨁ i, (Fin (d i) → F)) :
    DirectSum.toModule F (Fin s) V e a = ∑ i, e i (a i) := by
  conv_lhs => rw [← DirectSum.sum_univ_of a]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [← DirectSum.lof_eq_of F]; simp)

/-- For mutually orthogonal charts, the form on the combined chart is the sum of the forms on the
individual charts. -/
theorem chartsSum_form (B : V →ₗ[F] V →ₛₗ[σ] F) {s : ℕ} {d : Fin s → ℕ}
    (e : ∀ i, (Fin (d i) → F) →ₗ[F] V)
    (horth : ∀ i j, i ≠ j → ∀ x y, B (e i x) (e j y) = 0)
    (a b : ⨁ i, (Fin (d i) → F)) :
    B (DirectSum.toModule F (Fin s) V e a) (DirectSum.toModule F (Fin s) V e b) =
      ∑ i, B (e i (a i)) (e i (b i)) := by
  rw [chartsSum_apply, chartsSum_apply]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    first | exact horth _ _ hj _ _ | exact horth _ _ (Ne.symm hj) _ _
  · simp

/-- Two systems of orthogonal charts with equal Gram forms and with `g`, `h` acting by the same
matrices give an isometry `P` of `B` with `P g = h P` (so `g` and `h` are conjugate in the
isometry group). -/
theorem exists_isometry_of_charts (B : V →ₗ[F] V →ₛₗ[σ] F) (g h : V ≃ₗ[F] V) {s : ℕ}
    {d : Fin s → ℕ}
    (e e' : ∀ i, (Fin (d i) → F) →ₗ[F] V) (c : ∀ i, (Fin (d i) → F) →ₗ[F] (Fin (d i) → F))
    (he : ∀ i, Function.Injective (e i)) (he' : ∀ i, Function.Injective (e' i))
    (hint : DirectSum.IsInternal (fun i => LinearMap.range (e i)))
    (hint' : DirectSum.IsInternal (fun i => LinearMap.range (e' i)))
    (horth : ∀ i j, i ≠ j → ∀ x y, B (e i x) (e j y) = 0)
    (horth' : ∀ i j, i ≠ j → ∀ x y, B (e' i x) (e' j y) = 0)
    (hg : ∀ i x, g (e i x) = e i (c i x)) (hh : ∀ i x, h (e' i x) = e' i (c i x))
    (hJ : ∀ i x y, B (e' i x) (e' i y) = B (e i x) (e i y)) :
    ∃ P : V ≃ₗ[F] V, (∀ i x, P (e i x) = e' i x) ∧ (∀ u v, B (P u) (P v) = B u v) ∧
      ∀ u, P (g u) = h (P u) := by
  set φ := DirectSum.toModule F (Fin s) V e with hφ
  set φ' := DirectSum.toModule F (Fin s) V e' with hφ'
  let E : (⨁ i, (Fin (d i) → F)) ≃ₗ[F] V := LinearEquiv.ofBijective φ (chartsSum_bijective e he hint)
  let E' : (⨁ i, (Fin (d i) → F)) ≃ₗ[F] V :=
    LinearEquiv.ofBijective φ' (chartsSum_bijective e' he' hint')
  have hE : ∀ a, E a = φ a := fun a => rfl
  have hE' : ∀ a, E' a = φ' a := fun a => rfl
  have hlof : ∀ i x, E (DirectSum.lof F (Fin s) _ i x) = e i x := by
    intro i x; rw [hE, hφ]; simp
  have hlof' : ∀ i x, E' (DirectSum.lof F (Fin s) _ i x) = e' i x := by
    intro i x; rw [hE', hφ']; simp
  refine ⟨E.symm.trans E', ?_, ?_, ?_⟩
  · intro i x
    simp only [LinearEquiv.trans_apply]
    rw [← hlof i x, LinearEquiv.symm_apply_apply, hlof']
  · intro u v
    obtain ⟨a, rfl⟩ := E.surjective u
    obtain ⟨b, rfl⟩ := E.surjective v
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change B (DirectSum.toModule F (Fin s) V e' a) (DirectSum.toModule F (Fin s) V e' b) =
      B (DirectSum.toModule F (Fin s) V e a) (DirectSum.toModule F (Fin s) V e b)
    rw [chartsSum_form B e' horth', chartsSum_form B e horth]
    exact Finset.sum_congr rfl (fun i _ => hJ i _ _)
  · intro u
    obtain ⟨a, rfl⟩ := E.surjective u
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    have key : (E'.toLinearMap ∘ₗ E.symm.toLinearMap ∘ₗ g.toLinearMap ∘ₗ E.toLinearMap) =
        (h.toLinearMap ∘ₗ E'.toLinearMap) := by
      apply DirectSum.linearMap_ext
      intro i
      refine LinearMap.ext (fun x => ?_)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_comp,
        Function.comp_apply]
      rw [hlof, hg, ← hlof i (c i x), LinearEquiv.symm_apply_apply, hlof', hlof', hh]
    exact LinearMap.congr_fun key a

end NikolovSegal.KeyThm.T1.ClassNum
