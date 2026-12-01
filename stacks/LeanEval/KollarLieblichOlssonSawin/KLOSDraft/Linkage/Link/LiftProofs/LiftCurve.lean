module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Hilbert

set_option maxSynthPendingDepth 3

/-!
# Core of `exists_goodLift_curve` (book 7.5.15), assembled from the helper nodes
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

open KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

theorem exists_lift_core_curve {n r : ℕ} [IsIntegral X] [IsLocallyNoetherian X] (h : Hr X k f n r)
    (hk : IsHilbertian k) (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L)
    (S : Set X) (hS : S.Finite) (C : Set X)
    (hC : IsClosed C ∧ IsIrreducible C) (hCdim : topologicalKrullDim C = 1)
    {T : Scheme.{u}} (g : T ⟶ redSub C) [IsClosedImmersion g] [IsFinite (g ≫ redSubι C ≫ f)]
    (Ws : Set (Set X)) (hWs : Ws.Finite)
    (hW : ∀ W ∈ Ws, IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ τ : SecAlong (g ≫ redSubι C) L m,
      Stacks.Ample.nonvanishingLocus _ τ = Set.univ →
      ∃ (H : CodimOne X) (s : Γ(tensorPowModule X L m, ⊤)),
        pullbackGlobalSections (g ≫ redSubι C) _ s = τ ∧ (Stacks.Ample.nonvanishingLocus _ s)ᶜ = PD H ∧
          Disjoint (PD H) S ∧ (∀ W ∈ Ws, IsIrreducible (W ∩ PD H)) ∧ ∃ c : X, C ∩ PD H = {c} := by
  haveI := h.np.isProper
  haveI := h.np.charZero
  obtain ⟨m₁, hm₁⟩ := serre_surjective h.np L hL (g ≫ redSubι C)
  obtain ⟨m₂, hm₂⟩ := serre_generated h.np L hL (g ≫ redSubι C)
  obtain ⟨m₃, hm₃⟩ := exists_hilbert_member hk h.np L hL C hC hCdim g
  refine ⟨max (max (max m₁ m₂) m₃) 1, fun m hm τ hτ => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hm
  have hm2 : m₂ ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hm
  have hm4 : m₃ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm3 : 0 < m := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hm)
  obtain ⟨s₀, hs₀⟩ := hm₁ m hm1 τ
  have hMamp : Scheme.Modules.IsAmple X (tensorPowModule X L m) :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple X _).1 (isAmple_tensorPowModule L hL hm3)
  have hnv : ∀ y : T, (g ≫ redSubι C) y ∈ Stacks.Ample.nonvanishingLocus (tensorPowModule X L m)
      (secA (k := k) (f := f) s₀) := by
    intro y
    have hy : y ∈ Stacks.Ample.nonvanishingLocus _ τ := by rw [hτ]; trivial
    rw [← hs₀, nonvanishingLocus_pullbackGlobalSections] at hy
    exact hy
  let a₀ : Stacks.Bertini.globalSections k f (tensorPowModule X L m) := s₀
  obtain ⟨s, hs, hs0, hirr, hdS, hWI, hc⟩ := exists_good_member h (tensorPowModule X L m) hMamp
    (g ≫ redSubι C) a₀ (hm₂ m hm2) hnv S hS Ws hWs hW
    (fun s => ∃ c : X, C ∩ KLOS.Bertini.zeroLocus (tensorPowModule X L m) s = {c})
    (fun P hP hsc => hm₃ m hm4 a₀ hnv P hP hsc)
  obtain ⟨H, hH⟩ := exists_codimOne_of_irreducible _ s hs0 hirr
  refine ⟨H, s, hs.trans hs₀, hH, ?_, ?_, ?_⟩
  · rw [← hH]; exact hdS
  · intro W hWm; rw [← hH]; exact hWI W hWm
  · obtain ⟨c, hc⟩ := hc
    refine ⟨c, ?_⟩
    rw [← hH, compl_nonvanishingLocus_eq]
    exact hc

end KLOS.Link.Lift

end
