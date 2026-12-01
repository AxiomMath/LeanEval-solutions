module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspDiagonalKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOrbitTransport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspKernelSplit
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspKernelTerms AllCuspLogKernel
open AllCuspOrbitTransport AllCuspDiagonalKernel HyperbolicQuotient
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma summable_horizontal (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) :
    Summable (fun a => horizontalTerm χ i j g a r) :=
  summable_of_ne_finset_zero (horizontalTerm_zero_off_band χ i j g
    (show r ∈ Set.Icc r r from ⟨le_rfl,le_rfl⟩))

/-- Every group-subset subseries has the same justified finite horizontal interchange. -/
lemma restricted_horizontal (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (S : Set (effectiveGamma0 q)) (r : ℝ) :
    (∑' a : S, horizontalTerm χ i j g a.val r) =
      (Real.exp (-r/2):ℂ) * ∫ x in (0:ℝ)..1, conj (∑' a : S, term χ i j g a.val x r) := by
  classical
  let s : Finset S := (activeBand χ i j g r r).subtype (· ∈ S)
  have hmem (a : S) (ha : a ∉ s) : a.val ∉ activeBand χ i j g r r := by
    simpa only [s,Finset.mem_subtype] using ha
  rw [tsum_eq_sum (s:=s) (fun a ha => horizontalTerm_zero_off_band χ i j g ⟨le_rfl,le_rfl⟩ a.val (hmem a ha))]
  simp only [horizontalTerm,← Finset.mul_sum]
  congr 1
  have hi (a : S) : IntervalIntegrable (fun x => conj (term χ i j g a.val x r)) volume 0 1 :=
    (Complex.continuous_conj.comp ((continuous_term χ i j g a.val).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => r))))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_finsetSum (fun a _ => hi a)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
  have he : (∑' a : S, term χ i j g a.val x r)=∑ a ∈ s, term χ i j g a.val x r := tsum_eq_sum (s:=s) (fun a ha => term_zero_off_band χ i j g hx ⟨le_rfl,le_rfl⟩ a.val (hmem a ha))
  simp only [he,map_sum]

/-- Genuine diagonal projective-cusp transporter contribution. -/
def diagonalKernel (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) : ℂ :=
  ∑' a : {a : effectiveGamma0 q // Linked χ i j a}, horizontalTerm χ i j g a.val r

/-- Genuine off-diagonal transporter sum, before any analytic continuation. -/
def offKernel (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) : ℂ :=
  ∑' a : {a : effectiveGamma0 q // ¬Linked χ i j a}, horizontalTerm χ i j g a.val r

/-- The original full scalar kernel splits into actual diagonal and off-diagonal group sums. -/
theorem kernel_split (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) :
    kernel χ i j g r=diagonalKernel χ i j g r+offKernel χ i j g r := by
  exact ((summable_horizontal χ i j g r).tsum_subtype_add_tsum_subtype_compl
    {a | Linked χ i j a}).symm

/-- Identity scattering term: exactly Kronecker-delta times the conjugated logarithmic test. -/
theorem diagonalKernel_eq (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) :
    diagonalKernel χ i j g r=if i=j then conj (g.val r) else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl]
    have hs : {a : effectiveGamma0 q | Linked χ i i a} =
        (AllCuspStabilizer.stabilizer χ i : Set (effectiveGamma0 q)) := by
      ext a
      exact (linked_iff χ i i a).trans (and_iff_right rfl)
    change (∑' a : {a : effectiveGamma0 q | Linked χ i i a}, horizontalTerm χ i i g a.val r)=_
    rw [hs,restricted_horizontal χ i i g (AllCuspStabilizer.stabilizer χ i)]
    exact diagonal_eq χ i g r
  · have : IsEmpty {a : effectiveGamma0 q // Linked χ i j a} :=
      ⟨fun a => hij ((linked_iff χ i j a.val).mp a.property).1⟩
    simp [diagonalKernel,hij]

/-- Exact geometric identity plus off-diagonal kernel, with no postulated spectral operator. -/
theorem kernel_eq_diagonal_add_off (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) :
    kernel χ i j g r=(if i=j then conj (g.val r) else 0)+offKernel χ i j g r := by
  rw [kernel_split,diagonalKernel_eq]

end DirichletWeylBound.AllCuspKernelSplit
