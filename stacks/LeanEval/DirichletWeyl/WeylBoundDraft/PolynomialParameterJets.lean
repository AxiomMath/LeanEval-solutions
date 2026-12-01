module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialCoupledJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PolynomialParameterJets
open Complex MeasureTheory Set Filter CoupledPoissonDomination PolynomialCoupledJets
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mul {K : Set E} {f g : ℝ → E → ℂ}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hfb : JetsOn K f) (hgb : JetsOn K g) : JetsOn K (fun t x => f t x*g t x) := by
  intro n
  obtain ⟨C,A,hC,hfB⟩ := hfb n
  obtain ⟨D,B,hD,hgB⟩ := hgb n
  refine ⟨2^n*C*D,A+B,by positivity,?_⟩
  intro k hk t x hx
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*
        ‖iteratedFDeriv ℝ i (f t) x‖*‖iteratedFDeriv ℝ (k-i) (g t) x‖ :=
      norm_iteratedFDeriv_mul_le (hf t) (hg t) x (by simp)
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*(C*(1+|t|)^A)*(D*(1+|t|)^B) := by
      apply Finset.sum_le_sum
      intro i hi
      gcongr
      · exact hfB i (by have := Finset.mem_range.mp hi; omega) t x hx
      · exact hgB (k-i) (by omega) t x hx
    _ = 2^k*C*D*(1+|t|)^(A+B) := by
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul]
      have hs : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = 2^k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [hs,pow_add]
      ring
    _ ≤ _ := by gcongr; norm_num

lemma comp {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) {g : ℝ → ℝ → ℂ}
    (hg : ∀ t, ContDiffOn ℝ ∞ (g t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → JetsOn (Ici a) g) : JetsOn K (fun t x => g t (f x)) := by
  by_cases he : K.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn he hf.continuous.continuousOn
    intro n
    obtain ⟨C,A,hC,hgB⟩ := hb (f z) (hpos z) n
    obtain ⟨D,hD,hfB⟩ := compact_jet_bound hK hf n
    refine ⟨(n.factorial : ℝ)*C*D^n,A,by positivity,?_⟩
    intro k hk t x hx
    have hcomp := norm_iteratedFDeriv_comp_le'
      (f := f) (g := g t) (n := k) (N := ∞) (t := Ioi 0)
      (by rintro _ ⟨y,rfl⟩; exact hpos y) isOpen_Ioi.uniqueDiffOn (hg t) hf (by simp) x
      (C := C*(1+|t|)^A) (D := D)
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hpos x)]
        exact hgB i (hi.trans hk) t (f x) (hmin hx))
      (fun i hi hin => (hfB i (hin.trans hk) x hx).trans
        (by simpa using (pow_le_pow_right₀ hD hi)))
    apply hcomp.trans
    change (k.factorial : ℝ)*(C*(1+|t|)^A)*D^k ≤ _
    calc
      _ = (k.factorial : ℝ)*C*D^k*(1+|t|)^A := by ring
      _ ≤ _ := by gcongr
  · intro n
    exact ⟨0,0,le_rfl,fun k hk t x hx => False.elim (he ⟨x,hx⟩)⟩

end DirichletWeylBound.PolynomialParameterJets
