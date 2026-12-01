module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.AbsIrred
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.ClassSDefs

/-!
# `Q / Z(Q)` embeds in `PSL_m(K)` for absolutely irreducible `Q ≤ SL_m(K)`

The centre of an absolutely irreducible `Q ≤ SL_m(K)` consists of scalar matrices (Schur), so
`Q → PSL_m(K)` has kernel exactly `Z(Q)`.

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
* Schur's lemma for absolutely irreducible representations; Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, LMS Lecture Notes 129 (1990), §4.1.
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag Matrix NikolovSegal.MS.PSL

variable {m : ℕ} {K : Type} [Field K]

/-- The centre of an absolutely irreducible subgroup of `SL_m(K)` consists of scalars. -/
theorem center_le_scalars_of_absIrr (Q : Subgroup (SpecialLinearGroup (Fin m) K))
    (hQ : RandomGeneration.AschLinS.AbsIrrSL Q) {z : Q} (hz : z ∈ Subgroup.center Q) :
    (z : SpecialLinearGroup (Fin m) K) ∈ scalars m K := by
  have hcomm : ∀ X : Matrix (Fin m) (Fin m) K,
      X ∈ Submodule.span K (((↑) : SpecialLinearGroup (Fin m) K → Matrix (Fin m) (Fin m) K) ''
        (Q : Set (SpecialLinearGroup (Fin m) K))) →
      Commute X (z : SpecialLinearGroup (Fin m) K).1 := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      have := Subgroup.mem_center_iff.1 hz ⟨g, hg⟩
      have h2 := congrArg (fun x : Q => ((x : SpecialLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K)) this
      exact h2
    | zero => exact Commute.zero_left _
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul a x _ hx => exact hx.smul_left a
  have hall : ∀ X : Matrix (Fin m) (Fin m) K, Commute X (z : SpecialLinearGroup (Fin m) K).1 := by
    intro X
    apply hcomm
    rw [hQ]; trivial
  have hr : (z : SpecialLinearGroup (Fin m) K).1 ∈ Set.range (Matrix.scalar (Fin m) : K →+* Matrix (Fin m) (Fin m) K) :=
    Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j => hall _
  obtain ⟨c, hc⟩ := hr
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    exact ⟨1, one_pow _, Subsingleton.elim _ _⟩
  have hdet := (z : SpecialLinearGroup (Fin m) K).2
  rw [← hc, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hdet
  have hu : IsUnit c := isUnit_iff_ne_zero.2 fun h0' => by
    rw [h0', zero_pow h0.ne'] at hdet; exact zero_ne_one hdet
  obtain ⟨u, rfl⟩ := hu
  exact ⟨u, Units.ext (by simpa using hdet), hc.symm⟩

/-- **`Q / Z(Q)` embeds in `PSL_m(K)`** for absolutely irreducible `Q ≤ SL_m(K)`. -/
theorem exists_injective_quotCenter_projectiveSL [DecidableEq K] [Fintype K]
    (Q : Subgroup (SpecialLinearGroup (Fin m) K))
    (hQ : RandomGeneration.AschLinS.AbsIrrSL Q) :
    ∃ φ : (Q ⧸ Subgroup.center Q) →* projectiveSL m K, Function.Injective φ := by
  let φ0 : Q →* projectiveSL m K := (proj m K).comp Q.subtype
  have hker : φ0.ker = Subgroup.center Q := by
    ext z
    constructor
    · intro hz
      exact scalars_subgroupOf_le_center Q (proj_eq_one_iff.1 hz)
    · intro hz
      exact proj_eq_one_iff.2 (center_le_scalars_of_absIrr Q hQ hz)
  let e : (Q ⧸ Subgroup.center Q) ≃* φ0.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ0)
  exact ⟨φ0.range.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective⟩

end NikolovSegal.MS.APR
