module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Sections
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ExternalProofs.GeomConnBertini
import StacksFrontier.AlgebraicGeometry.AmplePowers.TensorPowerAmple
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# `lisci_geomConnected` (book 10.2.3), proved from Bertini connectedness

`W = ⋂ PD (H i)` with `H i ~sa H₀`; by `sa_iff_inQL` each `PD (H i)` is the zero set of a section of
a positive power of one ample `L`; those powers are ample, and Bertini's connectedness theorem
(`geometricallyConnected_of_ample_sci`) + `GeomConnTop` give `k[W] = k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.ExternalProofs

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

theorem lisci_geomConnected_aux {n r : ℕ} (h : Hr X k f n r) {r' : ℕ} (hr' : 0 < r')
    (H₀ : CodimOne X) (W : Set X) (hW : IsLisci (saOf X) n r' H₀ W)
    (hsymm : ∀ {x y : CodimOne X}, saOf X x y → saOf X y x)
    (htrans : ∀ {x y z : CodimOne X}, saOf X x y → saOf X y z → saOf X x z)
    (hex : ∀ {H₀ : CodimOne X}, saOf X H₀ H₀ →
      ∃ (L : X.Modules) (_ : IsInvertibleModule X L), IsAmple X L ∧ InQL L H₀)
    (hsa : ∀ (L : X.Modules) [IsInvertibleModule X L], IsAmple X L → ∀ {H₀ : CodimOne X},
      InQL L H₀ → ∀ H : CodimOne X, saOf X H H₀ ↔ InQL L H) :
    letI := gammaAlg (redSubι W ≫ f)
    Function.Bijective (algebraMap k Γ(redSub W, ⊤)) := by
  obtain ⟨hWc, hWi, hWd, H, hH, hWeq⟩ := hW
  have hr'n : r' ≤ n := by
    have h1 : topologicalKrullDim W ≤ topologicalKrullDim X :=
      (Topology.IsEmbedding.subtypeVal (p := (· ∈ W))).isInducing.topologicalKrullDim_le
    rw [hWd, h.dim] at h1
    exact_mod_cast h1
  have hmn : (n - r') + r' = n := by omega
  have key : ∃ (L : Fin (n - r') → X.Modules) (_ : ∀ i, IsInvertibleModule X (L i)),
      (∀ i, IsAmple X (L i)) ∧ ∃ s : ∀ i, Γ(L i, ⊤), W = ⋂ i, (nonvanishingLocus (L i) (s i))ᶜ := by
    by_cases hm : n - r' = 0
    · haveI : IsEmpty (Fin (n - r')) := by rw [hm]; infer_instance
      refine ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i,
        fun i => isEmptyElim i, ?_⟩
      rw [hWeq]; simp
    · let i0 : Fin (n - r') := ⟨0, Nat.pos_of_ne_zero hm⟩
      have hH₀ : saOf X H₀ H₀ := htrans (hsymm (hH i0)) (hH i0)
      obtain ⟨L, hLi, hLa, hLq⟩ := hex hH₀
      have hq : ∀ i, InQL L (H i) := fun i => (hsa L hLa hLq (H i)).1 (hH i)
      choose a ha s hs using hq
      refine ⟨fun i => tensorPowModule X L (a i), fun i => inferInstance, fun i =>
        Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple L (a i) (ha i) hLa, s, ?_⟩
      rw [hWeq]
      refine Set.iInter_congr fun i => ?_
      exact (hs i).symm
  obtain ⟨L, _, hL, s, hs⟩ := key
  exact geomConn_of_sections h.np L (fun i => (Stacks.AmpleBridge.isAmple_iff_isAmple X (L i)).1 (hL i)) s W hWc hs h.dim hr' hWd hmn

end KLOS.Link.ExternalProofs

end
