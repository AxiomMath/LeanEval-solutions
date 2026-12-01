module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Count.Typed

/-!
# Class numbers: quadratic forms are determined by polar form and diagonal values

Blueprint node: step C (counting), "Quadratic forms (char 2 orthogonal groups)" paragraph of
`BLUEPRINT-ClassNumber.md`, which yields the `(4 q⁴)^{dim V}` bound
(`card_conjClasses_quadIsometryGroup_le`).  Main results: `quad_sum_congr` and `quad_chart_congr`
(a quadratic form on a chart is determined by its values on basis vectors and its polar form).

Reference: G. E. Wall, J. Austral. Math. Soc. 3 (1963); input to Nikolov–Segal,
Ann. of Math. 165 (2007), arXiv:1102.3037.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.ClassNum

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- If `f i` and `f' i` have equal `Q`-values and equal pairwise polar values, then `Q` takes the
same value on `∑ f i` and `∑ f' i`. -/
theorem quad_sum_congr (Q : QuadraticForm F V) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f f' : ι → V) (h1 : ∀ i, Q (f i) = Q (f' i))
    (h2 : ∀ i j, QuadraticMap.polar Q (f i) (f j) = QuadraticMap.polar Q (f' i) (f' j)) :
    Q (∑ i ∈ s, f i) = Q (∑ i ∈ s, f' i) := by
  rw [QuadraticMap.map_sum, QuadraticMap.map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => h1 i
  · refine Finset.sum_congr rfl fun ij _ => ?_
    induction ij using Sym2.ind with
    | _ i j => simpa using h2 i j

/-- Two charts agreeing on `Q` and polar form of the basis vectors satisfy `Q (e x) = Q (e' x)`. -/
theorem quad_chart_congr (Q : QuadraticForm F V) {d : ℕ} (e e' : (Fin d → F) →ₗ[F] V)
    (h1 : ∀ a, Q (e (Pi.single a 1)) = Q (e' (Pi.single a 1)))
    (h2 : ∀ a b, QuadraticMap.polar Q (e (Pi.single a 1)) (e (Pi.single b 1)) =
      QuadraticMap.polar Q (e' (Pi.single a 1)) (e' (Pi.single b 1))) (x : Fin d → F) :
    Q (e x) = Q (e' x) := by
  have hx : ∀ e : (Fin d → F) →ₗ[F] V, e x = ∑ a, x a • e (Pi.single a 1) := by
    intro e
    have hx' : x = ∑ a, x a • (Pi.single a (1 : F) : Fin d → F) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hx']
    rw [map_sum]
    simp only [map_smul]
  rw [hx e, hx e']
  refine quad_sum_congr Q _ _ _ (fun a => ?_) (fun a b => ?_)
  · simp [QuadraticMap.map_smul, h1 a]
  · simp [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, h2 a b]

/-- The lifting property for quadratic forms: an isometry of the polar form that maps charts
with equal diagonal data onto each other preserves `Q`. -/
theorem quad_mem_of_charts (Q : QuadraticForm F V) (P : V ≃ₗ[F] V)
    (hP : ∀ u v, QuadraticMap.polarBilin Q (P u) (P v) = QuadraticMap.polarBilin Q u v)
    {s : ℕ} {d : Fin s → ℕ} (e e' : ∀ i, (Fin (d i) → F) →ₗ[F] V)
    (hint : DirectSum.IsInternal (fun i => LinearMap.range (e i)))
    (hPe : ∀ i x, P (e i x) = e' i x)
    (hex : ∀ i a, Q (e i (Pi.single a 1)) = Q (e' i (Pi.single a 1))) :
    P ∈ quadIsometryGroup Q := by
  have hpol : ∀ u v, QuadraticMap.polar Q (P u) (P v) = QuadraticMap.polar Q u v := fun u v => by
    simpa [QuadraticMap.polarBilin_apply_apply] using hP u v
  have hchart : ∀ i x, Q (P (e i x)) = Q (e i x) := by
    intro i x
    rw [hPe]
    refine quad_chart_congr Q (e' i) (e i) (fun a => (hex i a).symm) (fun a b => ?_) x
    rw [← hPe, ← hPe, hpol]
  have hsum : ∀ a : DirectSum (Fin s) (fun i => ↥(LinearMap.range (e i))),
      DirectSum.coeAddMonoidHom (fun i => LinearMap.range (e i)) a = ∑ i, (a i : V) := by
    classical
    intro a
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum_eq_sum_fintype]
    · rfl
    · intro i; rfl
  show ∀ v, Q (P v) = Q v
  intro u
  obtain ⟨a, rfl⟩ := hint.2 u
  classical
  rw [hsum, map_sum]
  refine quad_sum_congr Q _ _ _ (fun i => ?_) (fun i j => ?_)
  · obtain ⟨x, hx⟩ := (a i).2
    rw [← hx]; exact hchart i x
  · exact hpol _ _

end NikolovSegal.KeyThm.T1.ClassNum
