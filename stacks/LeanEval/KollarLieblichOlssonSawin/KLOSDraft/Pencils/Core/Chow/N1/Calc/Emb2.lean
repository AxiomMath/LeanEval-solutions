module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreImmersion
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Decomposition of `exists_very_ample_embedding`

* `O1 ι` : the pullback `ι^*O(1)` of the twisting sheaf along `ι : X ⟶ ℙ^m_k`;
* `exists_embedding_O1` (E2a) : ample `L` ⇒ closed immersion with `L^{m₀} ≅ ι^*O(1)`;
* `degree_congr_iso` : Snapper degrees are invariant under isomorphism of the sheaf;
(E2b is in `Emb2Hilb.lean`.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.Chow.N1.Calc.Emb2

open KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- `ι^*O(1)` for `ι : X ⟶ ℙ^m_k`. -/
def O1 (ι : X ⟶ PS m k) : X.Modules :=
  (Scheme.Modules.pullback (ι ≫ (projModelIso k m).hom)).obj
    (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf m (Spec (.of k)))

instance O1_invertible (ι : X ⟶ PS m k) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (O1 ι) := by
  have h : Stacks.Ample.IsInvertibleModule X (O1 ι) := by unfold O1; infer_instance
  exact h

/-- **(E2a.)** `L` ample on projective `X` ⇒ `L^{m₀} ≅ ι^*O(1)` for a closed immersion
`ι : X ↪ ℙ^m_k` over `k` (Stacks 01VS / 01VT). -/
theorem exists_embedding_O1 [IsProper f] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L) :
    ∃ (m : ℕ) (ι : X ⟶ PS m k) (_ : IsClosedImmersion ι) (_ : f = ι ≫ projModelToSpec k m)
      (m₀ : ℕ), 1 ≤ m₀ ∧ Nonempty (tensorPower X.presheaf X.ringCatSheaf.2 L (m₀ : ℤ) ≅ O1 ι) := by
  haveI : Stacks.Ample.IsInvertibleModule X L := ‹_›
  have hA : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr hL
  obtain ⟨d₀, hd₀, hall⟩ :=
    Stacks.AmpleFibreNeighbourhood.exists_generatesStalks_isImmersion_toProjectiveSpaceOver_of_isAmple
      f L hA
  obtain ⟨r, t, ht, himm⟩ := hall d₀ le_rfl
  set g := Stacks.ProjectiveFromSections.toProjectiveSpaceOver t ht f with hg
  have hgf : g ≫ (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k)) = f :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst t ht f
  haveI : IsProper (g ≫ (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k))) := by
    rw [hgf]; infer_instance
  haveI : IsProper g := IsProper.of_comp g (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k))
  haveI : IsClosedImmersion g := (IsClosedImmersion.iff_isProper_and_mono g).2 ⟨inferInstance, inferInstance⟩
  have hcomp : (g ≫ (projModelIso k r).inv) ≫ (projModelIso k r).hom = g := by simp
  refine ⟨r, g ≫ (projModelIso k r).inv, inferInstance, ?_, d₀, hd₀, ?_⟩
  · rw [Category.assoc, ← projModelIso_hom_structureMorphism k r, Iso.inv_hom_id_assoc]
    exact hgf.symm
  · obtain ⟨θ, -⟩ := AlgebraicGeometry.exists_iso_projectiveSpaceTwistingSheaf_toProjectiveSpaceOver
      t ht f
    unfold O1
    rw [hcomp]
    exact ⟨(Stacks.PowerFamilyBridge.tensorPowerModuleIso X L d₀) ≪≫ θ.symm⟩

/-- (Copied from `KLOS.intersectionNumber_tensorPowers`, `Linkage/Numerical/Divisors/Bridge.lean`,
which cannot be imported here: import cycle.) Scaling the entries of the constant family `L` by tensor powers `L^{e_j}` multiplies the
intersection number by `∏ e_j`. -/
theorem intersectionNumber_tensorPowers' [IsProper f] {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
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

/-- **(Homogeneity of the degree, up to isomorphism.)** If `L^{m₀} ≅ P` then
`(P^d · D_y) = m₀^d (L^d · D_y)`.  This is `KLOS.degreeFam_eq_of_iso`
(`Linkage/Numerical/Divisors/Bridge.lean`) specialised to the constant family. -/
theorem degree_eq_of_iso_tensorPower [IsProper f] (d : ℕ) (L P : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] (m₀ : ℕ)
    (e : tensorPower X.presheaf X.ringCatSheaf.2 L (m₀ : ℤ) ≅ P) (y : CodimOne X) :
    KLOS.degree k f d P y = (m₀ : ℤ) ^ d * KLOS.degree k f d L y := by
  unfold KLOS.degree
  split_ifs with h
  · have := intersectionNumber_tensorPowers' (k := k) (f := f) (KLOS.primeDivisorOf y).idealSheaf.subschemeι d h L (fun _ => m₀)
      (fun _ => P) (fun _ => ⟨e.symm⟩)
    simpa using this
  · simp

end KLOS.Chow.N1.Calc.Emb2

end
