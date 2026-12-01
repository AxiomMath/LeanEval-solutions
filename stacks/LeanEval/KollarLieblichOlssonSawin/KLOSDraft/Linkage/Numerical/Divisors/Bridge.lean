module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.CurveLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.LinSimilarSection
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm

set_option maxSynthPendingDepth 3

/-!
# Bridge from `~sa`-similar prime divisors to sections of tensor powers (book 8.9.6 (2) ⇒ (1))

* `degreeFam k f d M x`: the degree `(M_1 ⋯ M_d · D_x)` of a family of invertible sheaves on the
  prime divisor `D_x` (`degree` is the constant family).
* `exists_section_of_linSimilar`: if `s ~sa H` and `L` has class `[mH]` then some positive tensor
  power of `L` has a section vanishing exactly on `closure {s}`.
* `degreeFam_eq_of_iso`: `degreeFam` of tensor powers `L^{e_j}` is `∏ e_j · degree`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- `(M_1 ⋯ M_d · D_x)` for the prime divisor `D_x` (junk `0` if `dim D_x > d`). -/
def degreeFam (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f] (d : ℕ)
    (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
    (x : CodimOne X) : ℤ :=
  if h : topologicalKrullDim (primeDivisorOf x).idealSheaf.subscheme ≤ d then
    intersectionNumber k f (primeDivisorOf x).idealSheaf.subschemeι d h M
  else 0

theorem degree_eq_degreeFam (d : ℕ) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (x : CodimOne X) :
    degree k f d L x = degreeFam k f d (fun _ => L) x := rfl

/-- The zero locus of a global section of `M`. -/
abbrev zeroSupp (M : X.Modules) (t : Γ(M, ⊤)) : Set X :=
  (Stacks.Chow.zeroSchemeOfSection X M t).support

/-- **Bridge.** If `s ~sa H` is a prime divisor and `L` has class `[m H]`, some positive tensor
power of `L` has a global section whose zero locus is exactly `closure {s}`
(`n s` is Cartier for some `n`, `O(n s)` has the section `1`, and `m₁ s ~ m₂ H`). -/
theorem exists_section_of_linSimilar (hX : NPVar X k f) (H s : CodimOne X)
    (hs : LinSimilarAmple (primeDiv s) (primeDiv H)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) (hm : 1 ≤ m)
    (hL : HasDivClass L (m • primeDiv H)) :
    ∃ (e : ℕ) (M : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M)
      (t : Γ(M, ⊤)), 1 ≤ e ∧
      Nonempty (M ≅ Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (e : ℤ)) ∧
      zeroSupp M t = closure {s.1} :=
  KLOS.ODB.exists_section_of_linSimilar_aux hX H s hs L m hm hL

/-- Scaling the entries of the constant family `L` by tensor powers `L^{e_j}` multiplies the
intersection number by `∏ e_j`. -/
theorem intersectionNumber_tensorPowers {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (e : Fin d → ℕ)
    (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
    (hM : ∀ j, Nonempty (M j ≅
      Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (e j : ℤ))) :
    intersectionNumber k f i d hd M = (∏ j, (e j : ℤ)) * intersectionNumber k f i d hd (fun _ => L) := by
  classical
  let T : Fin d → X.Modules := fun q =>
    Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (e q : ℤ)
  haveI hT : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (T q) := fun q =>
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (e q : ℤ)))
  let F : Finset (Fin d) → Fin d → X.Modules := fun s q => if q ∈ s then T q else L
  haveI hF : ∀ s q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F s q) := by
    intro s q
    by_cases h : q ∈ s
    · simp only [F, if_pos h]; exact hT q
    · simp only [F, if_neg h]; infer_instance
  have key : ∀ s : Finset (Fin d), intersectionNumber k f i d hd (F s) =
      (∏ j ∈ s, (e j : ℤ)) * intersectionNumber k f i d hd (fun _ => L) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, one_mul]
      exact intersectionNumber_eq_of_forall_iso k f i d hd _ _ (fun q => ⟨eqToIso (by simp [F])⟩)
    | insert j s hj ih =>
      have h1 := intersectionNumber_update_tensorPower k f i d hd (F s) j (e j)
      rw [Finset.prod_insert hj, mul_assoc, ← ih, ← h1]
      haveI := fun q => isInvertible_update (F s) j
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 (F s j)
          (e j : ℤ)) q
      refine intersectionNumber_eq_of_forall_iso k f i d hd _ _ (fun q => ⟨eqToIso ?_⟩)
      by_cases hq : q = j
      · subst hq
        refine Eq.trans ?_ (Function.update_self q _ (F s)).symm
        simp [F, T, hj]
        rfl
      · refine Eq.trans ?_ (Function.update_of_ne hq _ (F s)).symm
        simp [F, hq]
  have h2 := key Finset.univ
  rw [← h2]
  exact intersectionNumber_eq_of_forall_iso k f i d hd _ _ (fun q =>
    ⟨(hM q).some ≪≫ eqToIso (by simp [F, T]; rfl)⟩)

/-- `degreeFam` of a family of invertible sheaves isomorphic to tensor powers `L^{e_j}`. -/
theorem degreeFam_eq_of_iso (d : ℕ) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (e : Fin d → ℕ)
    (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
    (hM : ∀ j, Nonempty (M j ≅
      Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (e j : ℤ)))
    (x : CodimOne X) :
    degreeFam k f d M x = (∏ j, (e j : ℤ)) * degree k f d L x := by
  unfold degreeFam degree
  split_ifs with h
  · exact intersectionNumber_tensorPowers (k := k) (f := f) _ d h L e M hM
  · simp

end KLOS

end
