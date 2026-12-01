module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.External
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.BridgeDirect
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ExternalProofs.SaIffInQL
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ExternalProofs.GeomConn
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ExternalProofs.Avoiding

set_option maxSynthPendingDepth 3

/-!
# Bridge L-link ← L-sim: `exists_ample_inQL`

Proved from L-sim's `exists_ample_section_of_isAmpleDiv`.  Kept out of `Link/External.lean` since
importing `Similarity/Recog.lean` there makes instance search in `Link/ResidueProofs/*` time out.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-- **Every ample prime divisor is in `|ℚL|_irr` for an ample `L`** (cluster L-sim; `L = 𝒪(mH₀)`). -/
theorem exists_ample_inQL (hX : NPVar X k f) {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀) :
    ∃ (L : X.Modules) (_ : IsInvertibleModule X L), IsAmple X L ∧ InQL L H₀ := by
  obtain ⟨L, hL, hamp, m, hm, s, hs⟩ := Lsim.exists_ample_section_of_isAmpleDiv_aux hX H₀ h₀.1
  refine ⟨L, hL, ?_, m, hm, ?_⟩
  · exact (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hamp
  · let e := Stacks.PowerFamilyBridge.tensorPowerModuleIso X L (m : ℤ)
    refine ⟨e.hom.app ⊤ s, ?_⟩
    rw [Stacks.Ample.nonvanishingLocus_congr e s]
    exact hs

/-- **The class of `H₀` for `~sa` is `|ℚL|_irr`** (cluster L-sim): if `L` is ample and `H₀` is the
zero set of a section of a power of `L` then `H ~sa H₀` iff `H` is such a zero set. -/
theorem sa_iff_inQL (hX : NPVar X k f) (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L)
    {H₀ : CodimOne X} (h₀ : InQL L H₀) (H : CodimOne X) : saOf X H H₀ ↔ InQL L H :=
  ExternalProofs.sa_iff_inQL_aux hX L hL h₀ H

/-- **Existence of irreducible members of `|ℚL|` avoiding a finite set** (Bertini 10.1.16;
cluster Bertini). -/
theorem exists_inQL_avoiding {n r : ℕ} (h : Hr X k f n r) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) (S : Set X) (hS : S.Finite) :
    ∃ H : CodimOne X, InQL L H ∧ Disjoint (PD H) S :=
  ExternalProofs.exists_inQL_avoiding_aux h L hL S hS

/-- **X-10.2.3** (cluster Bertini): an `L`-isci of positive dimension is geometrically connected
(`k[W] = k`). -/
theorem lisci_geomConnected {n r : ℕ} (h : Hr X k f n r) {r' : ℕ} (hr' : 0 < r') (H₀ : CodimOne X)
    (W : Set X) (hW : IsLisci (saOf X) n r' H₀ W) : GeomConn f W :=
  ExternalProofs.lisci_geomConnected_aux h hr' H₀ W hW saOf_symm saOf_trans
    (fun h₀ => exists_ample_inQL h.np h₀)
    (fun L _ hL _ h₀ H => sa_iff_inQL h.np L hL h₀ H)

end Link

end KLOS

end
