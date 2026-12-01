module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Levi
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.SLAut
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Bruhat
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Levi

/-!
# `AutCover` for the even special unitary group `UH σ (Fin (m+1))` (node `lfU-main`)

`UH = L · P⁺ P⁻ P⁺ P⁻ P⁺ P⁻ P⁺` (Bruhat + the `SU_2` torus identity); the Levi factor
`SL_{m+1}(F)` is covered by `sl_autCover`, each radical by `radical_cover`/`radical_cover_minus`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

variable {F : Type} [Field F] {σ : F ≃+* F}

/-- Parameters of a standard automorphism. -/
structure StdPar (σ : F ≃+* F) where
  u : Fˣ
  φ : F ≃+* F
  hφ : ∀ x, φ (σ x) = σ (φ x)

/-- The standard automorphism of a parameter. -/
@[expose] noncomputable def stdAut' (hσ : IsUnitaryInvolution σ) {m : ℕ} (π : StdPar σ) :
    MulAut (UH σ (Fin (m + 1))) :=
  stdAut hσ.invol (dU π.u) π.φ π.hφ

/-- A set `S ⊆ UH` is covered with `L` automorphisms, for every choice of standard parameters. -/
@[expose] def PCov (hσ : IsUnitaryInvolution σ) {m : ℕ} (S : Set (UH σ (Fin (m + 1)))) (L : ℕ) :
    Prop :=
  ∀ π : Fin L → StdPar σ, ∃ c : Fin L → UH σ (Fin (m + 1)),
    CoverSet S Set.univ (fun k => MulAut.conj (c k) * stdAut' hσ (π k))

open Pointwise in
theorem PCov.mul (hσ : IsUnitaryInvolution σ) {m : ℕ} {S T : Set (UH σ (Fin (m + 1)))} {L₁ L₂ : ℕ}
    (hS : PCov hσ S L₁) (hT : PCov hσ T L₂) : PCov hσ (S * T) (L₁ + L₂) := by
  intro π
  obtain ⟨c₁, h₁⟩ := hS (fun k => π (Fin.castAdd _ k))
  obtain ⟨c₂, h₂⟩ := hT (fun k => π (Fin.natAdd _ k))
  refine ⟨Fin.append c₁ c₂, ?_⟩
  have hm := h₁.mul h₂
  have hfun : (fun k : Fin (L₁ + L₂) =>
      (MulAut.conj (Fin.append c₁ c₂ k) * stdAut' hσ (π k) : MulAut (UH σ (Fin (m + 1))))) =
      Fin.append (fun k : Fin L₁ => (MulAut.conj (c₁ k) * stdAut' hσ (π (Fin.castAdd _ k)) :
          MulAut (UH σ (Fin (m + 1)))))
        (fun k : Fin L₂ => (MulAut.conj (c₂ k) * stdAut' hσ (π (Fin.natAdd _ k)) :
          MulAut (UH σ (Fin (m + 1))))) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp
  rw [hfun]
  exact hm

theorem radical_pcov : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F → ∀ m : ℕ,
    PCov hσ (Set.range (uPl σ) : Set (UH σ (Fin (m + 1)))) L := by
  obtain ⟨K₀, L, h⟩ := radical_cover
  refine ⟨K₀, L, fun F _ _ σ hσ hK m π => ?_⟩
  obtain ⟨c, hc⟩ := h F σ hσ hK m (fun k => (π k).u) (fun k => (π k).φ) (fun k => (π k).hφ)
  exact ⟨c, hc.mono subset_rfl (Set.subset_univ _)⟩

theorem radical_minus_pcov : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F → ∀ m : ℕ,
    PCov hσ (Set.range (lMi σ) : Set (UH σ (Fin (m + 1)))) L := by
  obtain ⟨K₀, L, h⟩ := radical_cover_minus
  refine ⟨K₀, L, fun F _ _ σ hσ hK m π => ?_⟩
  obtain ⟨c, hc⟩ := h F σ hσ hK m (fun k => (π k).u) (fun k => (π k).φ) (fun k => (π k).hφ)
  exact ⟨c, hc.mono subset_rfl (Set.subset_univ _)⟩

open CFSG.ComponentClassification in
theorem levi_pcov : ∃ K₀ M₁ : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F → ∀ m : ℕ, 2 ≤ m →
    PCov hσ (Set.range (leviH hσ.invol : Matrix.SpecialLinearGroup (Fin (m + 1)) F →* UH σ
        (Fin (m + 1))))
      M₁ := by
  obtain ⟨K₀, M₁, h⟩ := sl_autCover
  refine ⟨K₀, M₁, fun F _ _ σ hσ hK m hm π => ?_⟩
  have hSL := h (m + 1) (by omega) F hK
  let δ : Fin M₁ → MulAut (Matrix.SpecialLinearGroup (Fin (m + 1)) F) := fun k =>
    CatalogueBHigherLinearAction.slConjugation (m + 1) F (dU (π k).u) *
      CatalogueBHigherLinearField.slFieldAut (Fin (m + 1)) F (π k).φ
  obtain ⟨a, ha⟩ := hSL δ
  refine ⟨fun k => leviH hσ.invol (δ k (a k)), ?_⟩
  have hcov : CoverSet (Set.univ : Set (Matrix.SpecialLinearGroup (Fin (m + 1)) F)) Set.univ
      (fun k => δ k * MulAut.conj (a k)) := fun g _ => by
    obtain ⟨x, hx⟩ := ha g
    exact ⟨x, fun _ => trivial, hx⟩
  have hm := hcov.map (leviH hσ.invol)
    (β' := fun k => (MulAut.conj (leviH hσ.invol (δ k (a k))) * stdAut' hσ (π k) :
      MulAut (UH σ (Fin (m + 1)))))
    (fun k x => by
      rw [MulAut.mul_apply, MulAut.conj_apply]
      show leviH hσ.invol (δ k (a k)) * stdAut hσ.invol (dU (π k).u) (π k).φ (π k).hφ
          (leviH hσ.invol x) * (leviH hσ.invol (δ k (a k)))⁻¹ = _
      rw [stdAut_leviH hσ]
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, δ])
  rw [Set.image_univ] at hm
  exact hm.mono subset_rfl (Set.subset_univ _)

theorem levi_split (hσ : IsUnitaryInvolution σ) {m : ℕ} (a : GL (Fin (m + 1)) F)
    (h : σ ((a : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det) =
        (a : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det) :
    ∃ (a₀ : Matrix.SpecialLinearGroup (Fin (m + 1)) F) (δ : Fˣ) (hδ : σ (δ : F) = δ),
      levi hσ a h = leviH hσ.invol a₀ * levi hσ (dU δ) (by rw [det_dU]; exact hδ) := by
  set δ : Fˣ := Matrix.GeneralLinearGroup.det a with hδdef
  have hδval : (δ : F) = (a : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det :=
    Matrix.GeneralLinearGroup.val_det_apply a
  have hδ : σ (δ : F) = δ := by rw [hδval]; exact h
  have hdU : ((dU δ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = δ := det_dU
      δ
  have hdet : ((a * (dU δ)⁻¹ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = 1
      := by
    have h1 : (((dU δ)⁻¹ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det * δ = 1
        := by
      rw [← hdU, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    have h2 : (((dU δ)⁻¹ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
        (δ : F)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    rw [Units.val_mul, Matrix.det_mul, h2, hδval]
    exact mul_inv_cancel₀ (by rw [← hδval]; exact δ.ne_zero)
  have hdUσ : σ (((dU δ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det) =
      ((dU δ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det := by
    rw [hdU]; exact hδ
  refine ⟨⟨_, hdet⟩, δ, hδ, ?_⟩
  have hσ0 : σ (((a * (dU δ)⁻¹ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det) =
      ((a * (dU δ)⁻¹ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det := by
    rw [hdet, map_one]
  have e : leviH hσ.invol ⟨_, hdet⟩ = levi hσ (a * (dU δ)⁻¹) hσ0 := by
    apply UH.ext_mat
    rw [levi_mat]
    exact (congrArg (fun x : GL (Fin (m + 1) ⊕ Fin (m + 1)) F =>
      (x : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F))
      (leviH_val hσ.invol (⟨_, hdet⟩ : Matrix.SpecialLinearGroup (Fin (m + 1)) F))).trans
      ((leviGL_val σ _).trans (by
        rw [show (Matrix.SpecialLinearGroup.toGL (⟨_, hdet⟩ : Matrix.SpecialLinearGroup
            (Fin (m + 1)) F)) =
          a * (dU δ)⁻¹ from Units.ext rfl]))
  rw [e, ← levi_mul hσ _ _ hσ0 hdUσ (by rw [inv_mul_cancel_right]; exact h)]
  exact levi_congr hσ (by group) _ _


theorem PCov.mono (hσ : IsUnitaryInvolution σ) {m : ℕ} {S T : Set (UH σ (Fin (m + 1)))} {L : ℕ}
    (h : PCov hσ S L) (hT : T ⊆ S) : PCov hσ T L := fun π => by
  obtain ⟨c, hc⟩ := h π
  exact ⟨c, hc.mono hT subset_rfl⟩

open Pointwise in
/-- `UH σ (Fin (m+1)) = L · P⁺ P⁻ P⁺ P⁻ P⁺ P⁻ P⁺`. -/
theorem uh_decomp (hσ : IsUnitaryInvolution σ) {m : ℕ} (g : UH σ (Fin (m + 1))) :
    g ∈ (Set.range (leviH hσ.invol : Matrix.SpecialLinearGroup (Fin (m + 1)) F →* UH σ
        (Fin (m + 1)))) *
      Set.range (uPl σ : skew σ (Fin (m + 1)) → UH σ (Fin (m + 1))) *
      Set.range (lMi σ : skew σ (Fin (m + 1)) → UH σ (Fin (m + 1))) *
      Set.range (uPl σ : skew σ (Fin (m + 1)) → UH σ (Fin (m + 1))) *
      Set.range (lMi σ : skew σ (Fin (m + 1)) → UH σ (Fin (m + 1))) *
      Set.range (uPl σ : skew σ (Fin (m + 1)) → UH σ (Fin (m + 1))) *
      Set.range (lMi σ : skew σ (Fin (m + 1)) → UH σ (Fin (m + 1))) *
      Set.range (uPl σ : skew σ (Fin (m + 1)) → UH σ (Fin (m + 1))) := by
  obtain ⟨a, h, S₁, T, S₂, rfl⟩ := bruhat hσ g
  obtain ⟨a₀, δ, hδ, hl⟩ := levi_split hσ a h
  obtain ⟨p, q, r, s, hp, hq, hr, hs, ht⟩ := torus_prod4 (m := m) hσ (δ : F) hδ δ.ne_zero
  rw [hl]
  simp only [Units.mk0_val] at ht
  rw [ht]
  have e1 : uM σ (p • E00 F m) (cj_smul_E00 p hp) = uPl σ ⟨p • E00 F m, (mem_skew σ).2
      (cj_smul_E00 p hp)⟩ := rfl
  have e2 : lM σ (q • E00 F m) (cj_smul_E00 q hq) = lMi σ ⟨q • E00 F m, (mem_skew σ).2
      (cj_smul_E00 q hq)⟩ := rfl
  have e3 : uM σ (r • E00 F m) (cj_smul_E00 r hr) = uPl σ ⟨r • E00 F m, (mem_skew σ).2
      (cj_smul_E00 r hr)⟩ := rfl
  have e4 : lM σ (s • E00 F m) (cj_smul_E00 s hs) = lMi σ ⟨s • E00 F m, (mem_skew σ).2
      (cj_smul_E00 s hs)⟩ := rfl
  rw [e1, e2, e3, e4]
  simp only [← mul_assoc]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul
    (Set.mul_mem_mul (Set.mul_mem_mul ⟨a₀, rfl⟩ ⟨_, rfl⟩) ⟨_, rfl⟩) ⟨_, rfl⟩) ⟨_, rfl⟩) ⟨_, rfl⟩)
        ⟨_, rfl⟩) ⟨_, rfl⟩

open CFSG.ComponentClassification in
theorem uh_pcov : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F → ∀ m : ℕ, 2 ≤ m →
    PCov hσ (Set.univ : Set (UH σ (Fin (m + 1)))) L := by
  obtain ⟨K₁, L₁, h₁⟩ := radical_pcov
  obtain ⟨K₂, L₂, h₂⟩ := radical_minus_pcov
  obtain ⟨K₃, M₁, h₃⟩ := levi_pcov
  refine ⟨max K₁ (max K₂ K₃), M₁ + L₁ + L₂ + L₁ + L₂ + L₁ + L₂ + L₁, fun F _ _ σ hσ hK m hm => ?_⟩
  have k1 : K₁ < Nat.card F := lt_of_le_of_lt (le_max_left _ _) hK
  have k2 : K₂ < Nat.card F := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hK
  have k3 : K₃ < Nat.card F := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hK
  have P := h₁ F σ hσ k1 m
  have M := h₂ F σ hσ k2 m
  have Lv := h₃ F σ hσ k3 m hm
  have := (((((((Lv.mul hσ P).mul hσ M).mul hσ P).mul hσ M).mul hσ P).mul hσ M).mul hσ P)
  exact this.mono hσ fun g _ => uh_decomp hσ g

end NikolovSegal.Quasisimple.LargeField.U
