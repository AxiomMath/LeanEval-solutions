module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsSep

set_option maxSynthPendingDepth 3

/-!
# Ratios of sections of `𝒪(E)` are ratios of rational functions
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.ProjectiveFromSections

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- The rational function underlying a section of `𝒪(E)` over `W`. -/
def odVal {E : Div X} {W : X.Opens} (s : Γ(KLOS.OD E, W)) : X.functionField :=
  (show KLOS.odGroup E W from s).1

/-- In `𝒪(E) ⊂ K(X)` the ratio of two global sections is the quotient of the rational functions. -/
theorem od_ratio_germ (E : Div X) [Stacks.Ample.IsInvertibleModule X (KLOS.OD E)] {n : ℕ}
    (σ : Fin (n + 1) → Γ(KLOS.OD E, ⊤)) (i j : Fin (n + 1))
    (hη : genericPoint X ∈ nvCover σ i) :
    X.presheaf.germ (nvCover σ i) (genericPoint X) hη (ratio σ i j) *
      odVal (σ i) = odVal (σ j) := by
  have h := ratio_smul σ i j
  have hW : ((nvCover σ i : X.Opens) : Set X).Nonempty := ⟨_, hη⟩
  haveI : Nonempty (nvCover σ i) := ⟨⟨_, hη⟩⟩
  have e1 : ∀ s : Γ(KLOS.OD E, ⊤), odVal (resT (nvCover σ i) s) = odVal s := fun s =>
    KLOS.odRes_val_of_nonempty E (le_top : nvCover σ i ≤ ⊤) hW s
  have h1 := congrArg odVal h
  rw [e1] at h1
  have e2 : odVal (ratio σ i j • resT (nvCover σ i) (σ i)) =
      KLOS.odGerm (nvCover σ i) (ratio σ i j) * odVal (resT (nvCover σ i) (σ i)) := rfl
  rw [e2, e1, KLOS.odGerm_of_nonempty] at h1
  exact h1

section Theta

open Stacks.SectionsVanishingOnSubscheme

variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KLOS.KStr X κ} {D : KLOS.Div X}
  [hOD : Stacks.Ample.IsInvertibleModule X (KLOS.OD D)] (hD : D.IsLocPrincipal)
  (hmodel : ∀ m : ℕ, 1 ≤ m → KLOS.VeryAmpleModel S (m • D)) (z : X) (hz : IsClosed ({z} : Set X))

/-- The rational function of `θ(b_j)` over that of `θ(b_i)` is the germ of the ratio of the
sections `b_j / b_i`. -/
theorem theta_ratio_germ (hc : KLOS.IsConstantField X κ) (m : ℕ) (hm : 1 ≤ m) {N : ℕ}
    (b : Module.Basis (Fin (N + 1)) κ (vanishingSections κ S.g (KLOS.ptIdeal z hz) (KLOS.OD D) (m : ℤ)))
    (i j : Fin (N + 1))
    (hη : genericPoint X ∈ nvCover (basisSection κ S.g b) i) :
    X.presheaf.germ (nvCover (basisSection κ S.g b) i) (genericPoint X) hη
        (ratio (basisSection κ S.g b) i j) *
      ((KLOS.theta hD hmodel z hz m hm (b i) : KLOS.L κ (m • D)) : X.functionField) =
      ((KLOS.theta hD hmodel z hz m hm (b j) : KLOS.L κ (m • D)) : X.functionField) := by
  haveI := KLOS.OD_isInvertibleModule (hD.nsmul m)
  set Mo := (hmodel m hm).toSheafModel with hMo
  let Φ := KLOS.modelIso hD hmodel m hm ≪≫ Mo.isoOD
  let t := basisSection κ S.g b
  let σ : Fin (N + 1) → Γ(KLOS.OD (m • D), ⊤) := fun j =>
    Φ.hom.app ⊤ (t j)
  have hσ : ∀ j, odVal (σ j) = ((KLOS.theta hD hmodel z hz m hm (b j) : KLOS.L κ (m • D)) :
      X.functionField) := by
    intro j
    have h1 := KLOS.e_theta hD hmodel m hm (b j)
    have h2 := Mo.isoOD_e hc (KLOS.theta hD hmodel z hz m hm (b j))
    have h3 : σ j = (Mo.isoOD.hom.val.app (Opposite.op ⊤)).hom
        (Mo.e (KLOS.theta hD hmodel z hz m hm (b j))) := by
      rw [h1]; rfl
    rw [h3, h2]
    rfl
  have hrat := Stacks.ProductFamilyRatio.ratio_congr Φ t i j
  have hle := Stacks.ProductFamilyRatio.nvCover_congr_le Φ t i
  have hησ : genericPoint X ∈ nvCover σ i := by
    have := Stacks.Ample.nonvanishingLocus_congr Φ (t i)
    have h' : genericPoint X ∈ Stacks.Ample.nonvanishingLocus (KLOS.OD (m • D)) (σ i) := by
      rw [this]; exact hη
    exact h'
  have hod := od_ratio_germ (m • D) σ i j hησ
  rw [hσ i, hσ j, hrat] at hod
  have hg := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hle) (genericPoint X) hησ
    (ratio t i j)
  rw [← hod]
  congr 1
  exact hg.symm

end Theta

end KLOS.HP647.Leaf

end
