module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# Polynomial functions on a finite-dimensional space (helper for `Bertini/Tuple`)

`IsPolyFn φ`: `φ : V → k` is given by a polynomial in the coordinates.  Used to run the
"first the prefix, then the last section" Fubini argument for tuples of sections, where the
fibre of a polynomial function over a fixed prefix is again a polynomial function
(`IsPolyFn.comp_affine`).
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.Tuple

open MvPolynomial

variable {k : Type*} [Field k]

/-- A function on a finite-dimensional `k`-space given by a polynomial in the coordinates. -/
def IsPolyFn {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (φ : V → k) : Prop :=
  ∃ F : MvPolynomial (Fin (Module.finrank k V)) k, ∀ s, φ s = eval (coords s) F

theorem isPolyFn_eval {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (F : MvPolynomial (Fin (Module.finrank k V)) k) : IsPolyFn (k := k) (V := V)
      (fun s => eval (coords s) F) := ⟨F, fun _ => rfl⟩

theorem IsPolyFn.mul {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {φ ψ : V → k} (hφ : IsPolyFn φ) (hψ : IsPolyFn ψ) : IsPolyFn (fun s => φ s * ψ s) := by
  obtain ⟨F, hF⟩ := hφ
  obtain ⟨G, hG⟩ := hψ
  exact ⟨F * G, fun s => by simp [hF, hG]⟩

/-- A polynomial function composed with an affine map is a polynomial function. -/
theorem IsPolyFn.comp_affine {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] {φ : W → k} (hφ : IsPolyFn φ)
    (ℓ : V →ₗ[k] W) (w : W) : IsPolyFn (fun s : V => φ (ℓ s + w)) := by
  classical
  obtain ⟨F, hF⟩ := hφ
  let b := Module.finBasis k V
  let A : Fin (Module.finrank k W) → MvPolynomial (Fin (Module.finrank k V)) k := fun i =>
    ∑ j, C ((Module.finBasis k W).repr (ℓ (b j)) i) * X j + C (coords w i)
  refine ⟨bind₁ A F, fun s => ?_⟩
  have h1 : ∀ i, coords (ℓ s + w) i = eval (coords s) (A i) := by
    intro i
    have hs : ℓ s = ∑ j, b.repr s j • ℓ (b j) := by
      calc ℓ s = ℓ (∑ j, b.repr s j • b j) := by rw [b.sum_repr]
        _ = _ := by rw [map_sum]; simp only [map_smul]
    simp only [A, coords, map_add, map_sum, map_mul, eval_C, eval_X]
    rw [hs]
    simp [map_sum, Finset.sum_apply, mul_comm, b]
  show φ (ℓ s + w) = eval (coords s) (bind₁ A F)
  have hc : coords (ℓ s + w) = fun i => eval (coords s) (A i) := funext h1
  rw [hF, hc]
  exact (eval₂Hom_bind₁ (RingHom.id k) (coords s) A F).symm

/-- Over an infinite field, a polynomial function which is not identically zero is nonzero for
general arguments. -/
theorem IsPolyFn.isGeneral_ne_zero [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {φ : V → k} (hφ : IsPolyFn φ) (h : ∃ s, φ s ≠ 0) :
    IsGeneral (k := k) (V := V) (fun s => φ s ≠ 0) := by
  obtain ⟨F, hF⟩ := hφ
  obtain ⟨s, hs⟩ := h
  refine ⟨F, ?_, fun t ht => by show φ t ≠ 0; rw [hF]; exact ht⟩
  rintro rfl
  simp [hF] at hs

/-- A general condition (over an infinite field) is met in the nonvanishing locus of any
polynomial function which is not identically zero. -/
theorem _root_.KLOS.Bertini.IsGeneral.exists_polyFn_ne_zero [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {P : V → Prop} (hP : IsGeneral (k := k) P) {φ : V → k}
    (hφ : IsPolyFn φ) (h : ∃ s, φ s ≠ 0) : ∃ s, φ s ≠ 0 ∧ P s :=
  ((hφ.isGeneral_ne_zero h).and hP).exists

end KLOS.Bertini.Tuple

end
