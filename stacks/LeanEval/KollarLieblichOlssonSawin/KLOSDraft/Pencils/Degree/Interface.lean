module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Main

set_option maxSynthPendingDepth 3

/-!
# `degreeCompatible_of_pencilFamily` (book 6.4.8 + 6.4.11, transport form)

An ample, complete, compatible family of algebraic t-pencils on `X` whose image under `φ` consists
of algebraic t-pencils on `Y` yields `φ`-compatible ample degree functions on divisors.
Proof: apply `exists_pDeg_eq` on `X` and on `Y` (family `TPencil.map φ '' P`), with a selection of
pencils on `X` in general position for all relevant subvarieties and the centres of both sides,
transported to `Y`; `pDeg_map` identifies the two topological degree functions.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}}

/-- **Book 6.4.8 + 6.4.11, transport form.** -/
theorem degreeCompatible_of_pencilFamily {Y : Scheme.{u}} {k l : Type u} [Field k] [Field l]
    {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of l)} (hX : NPVar X k f) (hY : NPVar Y l g)
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsProper f] [IsProper g] (d : ℕ) (hd1 : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (φ : X ≃ₜ Y) (P : Set (Set (Set (CodimOne X))))
    (hP : IsCompatibleFamily P ∧ IsCompleteFamily P)
    (hQX : ∀ 𝒟 ∈ P, IsQCartierPencilCof f 𝒟)
    (hQY : ∀ 𝒟 ∈ P, IsQCartierPencilCof g (TPencil.map φ 𝒟)) :
    ∃ (LX : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 LX)
      (LY : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 LY),
      Scheme.Modules.IsAmple X LX ∧ Scheme.Modules.IsAmple Y LY ∧
      DegreeCompatible f g d φ LX LY := by
  obtain ⟨hcomp, hcompl⟩ := hP
  have hdY : topologicalKrullDim Y = (d + 1 : ℕ) := by
    rw [← topologicalKrullDim_eq_of_homeomorph φ]; exact hdX
  have hQY' : ∀ 𝒟' ∈ TPencil.map φ '' P, IsQCartierPencilCof g 𝒟' := by
    rintro _ ⟨𝒟, h𝒟, rfl⟩; exact hQY 𝒟 h𝒟
  obtain ⟨LX, iX, hAX, hXdeg⟩ := exists_pDeg_eq hX d hd1 hdX P hcomp hcompl hQX
  obtain ⟨LY, iY, hAY, hYdeg⟩ := exists_pDeg_eq hY d hd1 hdY (TPencil.map φ '' P)
    (isCompatibleFamily_map φ hcomp) (isCompleteFamily_map φ hcompl)
    hQY'
  -- a selection of pencils on `X`
  choose σ hσP hσB using fun Z : Finset X => hcompl Z
  have hσX : IsSelection P ∅ σ := fun Z => ⟨hσP Z, by
    obtain ⟨B, hB, hGP⟩ := hσB Z
    exact ⟨B, hB, fun z hz => hGP z (by simpa using hz)⟩⟩
  have hσY : IsSelection (TPencil.map φ '' P) ∅ (selMap φ σ) := by
    simpa using isSelection_map φ hσX
  -- normalisers
  obtain ⟨z0⟩ := exists_codimOne hX d hd1 hdX
  have hex : ∀ r : ℕ, ∃ w : X, r ≤ d → height w = r := fun r => by
    by_cases h : r ≤ d
    · obtain ⟨w, hw⟩ := exists_point_height hX d hdX r (by omega)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨z0.1, fun h' => absurd h' h⟩
  choose N0 hN0 using hex
  let N : ℕ → X := fun r => if r = d then z0.1 else N0 r
  have hN : ∀ r, 1 ≤ r → r ≤ d → height (N r) = r := by
    intro r _ hr
    by_cases h : r = d
    · simp only [N, if_pos h]; subst h; exact height_of_codimOne hX r hdX z0
    · simp only [N, if_neg h]; exact hN0 r hr
  have hNd : N d = z0.1 := by simp [N]
  have hN' : ∀ r, 1 ≤ r → r ≤ d → height ((fun r => φ (N r)) r) = r := fun r h1 h2 => by
    simp only; rw [height_homeo]; exact hN r h1 h2
  have hdiv : ∀ x : CodimOne X, height x.1 = d := height_of_codimOne hX d hdX
  have key : ∀ x : CodimOne X, (cycleDegree k f LX x.1 : ℝ) / cycleDegree k f LX z0.1 =
      (cycleDegree l g LY (φ x.1) : ℝ) / cycleDegree l g LY (φ z0.1) := by
    intro x
    have h1 := hXdeg σ N hσX hN d hd1 le_rfl x.1 (hdiv x)
    have h2 := hYdeg (selMap φ σ) (fun r => φ (N r)) hσY hN' d hd1 le_rfl (φ x.1)
      (by rw [height_homeo]; exact hdiv x)
    rw [pDeg_map, h1, hNd] at h2
    exact h2
  have posX : ∀ x : CodimOne X, 0 < cycleDegree k f LX x.1 := fun x =>
    cycleDegree_pos hX LX hAX x.1 (by rw [hdiv x]; exact_mod_cast hd1)
  have posY : ∀ x : CodimOne X, 0 < cycleDegree l g LY (φ x.1) := fun x =>
    cycleDegree_pos hY LY hAY (φ x.1) (by rw [height_homeo, hdiv x]; exact_mod_cast hd1)
  refine ⟨LX, iX, LY, iY, hAX, hAY, ?_⟩
  refine ⟨(cycleDegree l g LY (φ z0.1) : ℚ) / cycleDegree k f LX z0.1, ?_, ?_⟩
  · have a := posX z0; have b := posY z0
    positivity
  · intro x
    rw [degree_eq_cycleDegree hY d hdY, degree_eq_cycleDegree hX d hdX]
    have kx := key x
    have a := posX z0; have b := posY z0; have c := posX x; have e := posY x
    have a' : (cycleDegree k f LX z0.1 : ℝ) ≠ 0 := by exact_mod_cast a.ne'
    have b' : (cycleDegree l g LY (φ z0.1) : ℝ) ≠ 0 := by exact_mod_cast b.ne'
    have e' : (cycleDegree l g LY (φ x.1) : ℝ) ≠ 0 := by exact_mod_cast e.ne'
    have : ((cycleDegree l g LY (codimOneEquiv φ x).1 : ℤ) : ℝ) =
        ((cycleDegree l g LY (φ z0.1) : ℝ) / cycleDegree k f LX z0.1) * cycleDegree k f LX x.1 := by
      rw [codimOneEquiv_apply]
      field_simp at kx ⊢
      linarith
    exact_mod_cast this

end KLOS

end
