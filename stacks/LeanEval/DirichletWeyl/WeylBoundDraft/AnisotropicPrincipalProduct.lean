module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalCoordinate

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalProduct
open Complex MeasureTheory Set ProductMellin AnisotropicHMellin
open AnisotropicPrincipalCoordinate AnisotropicContourRectangle

/-- Ordered common-line shift: the first k coordinates have moved from b to a. -/
def line (a b : ℝ) (k : ℕ) : Fin 4 → ℝ := fun i=>if i.val<k then a else b

lemma line_zero (a b : ℝ) : line a b 0=(fun _=>b) := by funext i;simp [line]
lemma line_four (a b : ℝ) : line a b 4=(fun _=>a) := by funext i;simp [line,i.isLt]

lemma update_left (a b : ℝ) (j : Fin 4) :
    Function.update (line a b j.val) j a=line a b (j.val+1) := by
  funext i
  by_cases hij : i=j
  · subst i;simp [line]
  · rw [Function.update_of_ne hij]
    have hne : i.val≠j.val := fun h=>hij (Fin.ext h)
    simp only [line]
    split_ifs <;> first | rfl | omega

lemma update_right (a b : ℝ) (j : Fin 4) :
    Function.update (line a b j.val) j b=line a b j.val := by
  rw [Function.update_eq_self_iff]
  simp [line]

lemma coordinate_holomorphic (F : Amplitude) (y a b R : ℝ) (_hab : a≤b) (hR : 0≤R)
    (hF : ∀s : Fin 4 → ℂ,(∀i,s i∈rectangle a b R) → ∀j,
      DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j))
    (j : Fin 4) (u : Fin 3 → ℝ) (hu : good u R) (z : ℂ) (hz : z∈rectangle a b R) :
    DifferentiableAt ℂ (fun w=>F (Function.update (fixed (line a b j.val) j u) j w) y) z := by
  let s := Function.update (fixed (line a b j.val) j u) j z
  have hs : ∀i,s i∈rectangle a b R := by
    intro i
    by_cases hij : i=j
    · subst i;simpa [s] using hz
    · simp only [s,Function.update_of_ne hij,rectangle,Set.mem_ofPred_eq]
      refine ⟨?_,?_⟩
      · rw [fixed_re]
        unfold line
        split_ifs
        · exact left_mem_uIcc
        · exact right_mem_uIcc
      · rw [uIcc_of_le (show -R≤R by linarith)]
        exact abs_le.mp (fixed_im hu i hij)
  have h := hF s hs j
  simpa only [s,Function.update_self,Function.update_idem] using h

/-- All four actual coordinate shifts, with their exact boundary/exterior errors retained. -/
theorem integral_shift {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (L : Fin 4 → ℝ)
    (F : Amplitude) (y : ℝ) {a b R : ℝ} (ha : 1/2<a) (hab : a≤b)
    (hR : 0≤R) (hy : R < |y|)
    (hF : ∀s : Fin 4 → ℂ,(∀i,s i∈rectangle a b R) → ∀j,
      DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j))
    (hi : ∀k : ℕ,k≤4 → Integrable (integrand χ L F y (line a b k))) :
    (∀j : Fin 4,Integrable (error χ L F y (line a b j.val) j a b R)) ∧
    (∫t : Space,integrand χ L F y (fun _=>b) t)=
      (∫t : Space,integrand χ L F y (fun _=>a) t)+
      ∑j : Fin 4,∫u : Fin 3 → ℝ,error χ L F y (line a b j.val) j a b R u := by
  have hj (j : Fin 4) := AnisotropicPrincipalCoordinate.integral_shift hq χ hχ L F y
    (line a b j.val) j ha hab hR hy (by
      intro i hi
      unfold line
      split_ifs <;> linarith)
    (coordinate_holomorphic F y a b R hab hR hF j)
    (by rw [update_left];exact hi _ (by omega))
    (by rw [update_right];exact hi _ (by omega))
  refine ⟨fun j=>(hj j).1,?_⟩
  have he (j : Fin 4) := (hj j).2
  simp only [update_left,update_right] at he
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  rw [Fin.sum_univ_four]
  norm_num [line_zero,line_four] at h0 h1 h2 h3 ⊢
  linear_combination h0+h1+h2+h3

end DirichletWeylBound.AnisotropicPrincipalProduct
