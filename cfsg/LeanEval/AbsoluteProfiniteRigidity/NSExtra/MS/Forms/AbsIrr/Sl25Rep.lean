module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Sl25Gen
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TwoDimPair
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TwoDimTraces

/-! # Faithful `2`-dimensional representations of `SL_2(5)`

Node 11 of `BLUEPRINT-AbsIrr.md` (Dickson, `n = 2`).  For an injective homomorphism
`ρ : SL_2(5) →* SL_2(F)` the images of the generators `sl25A`, `sl25B` have traces `0`, `-1` and
`tr(ρ(AB))` is a root of `t² + t - 1` (`rep_trace_A`, `rep_trace_B`, `rep_trace_AB`, using the
orders `4`, `3`, `5` and `TwoDimTraces.lean`).  If the image spans `M_2(F)`, the family `1, A, B, AB`
spans (`rep_span_top`); by `TwoDimPair.lean` the representation is then determined up to
`GL_2(F)`-conjugacy by the trace of `AB`, which gives the "at most two classes" statement
`sl25_two_dim_classes` in `QuasisimpleTwoDim.lean`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.AschLinS

variable {F : Type} [Field F]

private theorem sl25A_pow_four : sl25A ^ 4 = 1 := by decide +kernel
private theorem sl25A_pow_two : sl25A ^ 2 ≠ 1 := by decide +kernel
private theorem sl25B_pow_three : sl25B ^ 3 = 1 := by decide +kernel
private theorem sl25B_ne_one : sl25B ≠ 1 := by decide +kernel
private theorem sl25AB_pow_five : (sl25A * sl25B) ^ 5 = 1 := by decide +kernel
private theorem sl25AB_ne_one : sl25A * sl25B ≠ 1 := by decide +kernel

/-- The matrix of `ρ x`. -/
abbrev repMat (ρ : SpecialLinearGroup (Fin 2) (ZMod 5) →* SpecialLinearGroup (Fin 2) F)
    (x : SpecialLinearGroup (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) F := (ρ x : Matrix _ _ F)

variable {ρ : SpecialLinearGroup (Fin 2) (ZMod 5) →* SpecialLinearGroup (Fin 2) F}

private theorem repMat_pow (n : ℕ) (x : SpecialLinearGroup (Fin 2) (ZMod 5)) :
    repMat ρ x ^ n = repMat ρ (x ^ n) := by
  simp [repMat]

private theorem repMat_eq_one_iff (hρ : Function.Injective ρ) (x : SpecialLinearGroup (Fin 2) (ZMod 5)) :
    repMat ρ x = 1 ↔ x = 1 := by
  exact ⟨fun h => hρ (by rw [map_one]; exact Subtype.ext h), fun h => by subst h; simp [repMat]⟩

/-- A faithful `2`-dimensional representation sends `sl25A` (of order `4`) to a matrix of trace `0`. -/
theorem rep_trace_A (hρ : Function.Injective ρ) : trace (repMat ρ sl25A) = 0 := by
  refine trace_eq_zero_of_pow_four (ρ sl25A).2 ?_ ?_
  · rw [repMat_pow]; exact (repMat_eq_one_iff hρ _).2 sl25A_pow_four
  · rw [repMat_pow]; exact fun h => sl25A_pow_two ((repMat_eq_one_iff hρ _).1 h)

/-- A faithful `2`-dimensional representation sends `sl25B` (of order `3`) to a matrix of trace `-1`. -/
theorem rep_trace_B (hρ : Function.Injective ρ) : trace (repMat ρ sl25B) = -1 := by
  refine trace_eq_neg_one_of_pow_three (ρ sl25B).2 ?_ ?_
  · rw [repMat_pow]; exact (repMat_eq_one_iff hρ _).2 sl25B_pow_three
  · exact fun h => sl25B_ne_one ((repMat_eq_one_iff hρ _).1 h)

/-- A faithful `2`-dimensional representation sends `sl25A * sl25B` (of order `5`) to a matrix whose trace `t` satisfies `t ^ 2 + t - 1 = 0`. -/
theorem rep_trace_AB (hρ : Function.Injective ρ) :
    trace (repMat ρ (sl25A * sl25B)) ^ 2 + trace (repMat ρ (sl25A * sl25B)) - 1 = 0 := by
  refine trace_sq_add_of_pow_five (ρ _).2 ?_ ?_
  · rw [repMat_pow]; exact (repMat_eq_one_iff hρ _).2 sl25AB_pow_five
  · exact fun h => sl25AB_ne_one ((repMat_eq_one_iff hρ _).1 h)

/-- The inverse of a determinant-one `2 × 2` matrix is `tr X • 1 - X`. -/
theorem adjugate_eq_of_det_one' (X : SpecialLinearGroup (Fin 2) F) :
    ((X⁻¹ : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      trace (X : Matrix (Fin 2) (Fin 2) F) • 1 - (X : Matrix (Fin 2) (Fin 2) F) := by
  show adjugate (X : Matrix (Fin 2) (Fin 2) F) = _
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two]

/-- If the image of `ρ` spans `M_2(F)` then `1, A, B, AB` do. -/
theorem rep_span_top
    (hs : Submodule.span F (((↑) : SpecialLinearGroup (Fin 2) F → Matrix (Fin 2) (Fin 2) F) ''
      (ρ.range : Set (SpecialLinearGroup (Fin 2) F))) = ⊤) :
    ⊤ ≤ Submodule.span F (Set.range (mvec (repMat ρ sl25A) (repMat ρ sl25B))) := by
  set S := Submodule.span F (Set.range (mvec (repMat ρ sl25A) (repMat ρ sl25B))) with hS
  have hdA := (ρ sl25A).2
  have hdB := (ρ sl25B).2
  have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        rw [mvec_mul]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  have h1 : (1 : Matrix (Fin 2) (Fin 2) F) ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hA : repMat ρ sl25A ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hB : repMat ρ sl25B ∈ S := Submodule.subset_span ⟨2, rfl⟩
  have hall : ∀ g : SpecialLinearGroup (Fin 2) (ZMod 5), repMat ρ g ∈ S := by
    intro g
    have hg : g ∈ Subgroup.closure {sl25A, sl25B} := by rw [sl25_closure_eq_top]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact hA
      · exact hB
    | one => simpa [repMat] using h1
    | mul x y _ _ hx hy => simpa [repMat] using hmul _ hx _ hy
    | inv x _ hx =>
      simp only [repMat, map_inv]
      rw [adjugate_eq_of_det_one']
      exact sub_mem (Submodule.smul_mem _ _ h1) hx
  rw [← hs]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact hall g

end NikolovSegal.MS.Forms.AbsIrr
