module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AmpleConv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.DivSet
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AmpleCritGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow

set_option maxSynthPendingDepth 3

/-!
# `AmpleCrit` from an ample section (helpers for `Recog.lean`, book 8.5.15 ⇒)

`exists_section_prescribed` is the Serre-vanishing/gluing step: for `D` closed and closed points
`p ≠ q` outside `D`, some power of the line bundle has a section agreeing with a power of `s` along
`D`, nonvanishing at `p` and vanishing at `q`.  `ampleCrit_of_section_prescribed` deduces `AmpleCrit`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **Serre vanishing + gluing** (via `Link.Lift.exists_glue`, `serre_generated'`). -/
theorem exists_section_prescribed (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    {m : ℕ} (hm : 0 < m) (s : Γ(tpow X L m, ⊤)) (D : Set X) (hD : IsClosed D) (p q : X)
    (hp : IsClosed ({p} : Set X)) (hq : IsClosed ({q} : Set X)) (hpq : p ≠ q)
    (hpD : p ∉ D) (hqD : q ∉ D) :
    ∃ (M : ℕ) (t : Γ(tpow X L M, ⊤)), 1 ≤ M ∧ zeroSetOf (tpow X L M) t ∩ D = zeroSetOf (tpow X L m) s ∩ D ∧
      p ∉ zeroSetOf (tpow X L M) t ∧ q ∈ zeroSetOf (tpow X L M) t := by
  haveI : Stacks.Ample.IsInvertibleModule X L := inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L)
  have hL' : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL
  have hs' := Stacks.Ample.nonvanishingLocus_congr (Gen.tpowIso L m) s
  obtain ⟨M, t, hM, h1, h2, h3⟩ := exists_prescribed_tensor hX L hL' hm
    ((Gen.tpowIso L m).hom.app ⊤ s) D hD p q hp hq hpq hpD hqD
  refine ⟨M, ((Gen.tpowIso L M).inv.app ⊤ t), hM, ?_, ?_, ?_⟩
  all_goals
    have ht' : Stacks.Ample.nonvanishingLocus (tpow X L M) ((Gen.tpowIso L M).inv.app ⊤ t) =
        Stacks.Ample.nonvanishingLocus _ t :=
      Stacks.Ample.nonvanishingLocus_congr (Gen.tpowIso L M).symm t
  · unfold zeroSetOf
    rw [ht', h1, hs']
  · unfold zeroSetOf
    rw [ht']; exact fun h => h h2
  · unfold zeroSetOf
    rw [ht']; exact h3

theorem ampleCrit_of_section_prescribed (hX : NPVar X k f) (x : CodimOne X) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (m : ℕ) (hm : 0 < m) (s : Γ(tpow X L m, ⊤)) (hs : zeroSetOf (tpow X L m) s = closure {x.1}) :
    AmpleCrit X x := by
  haveI := compactSpace_of_isAmple hL
  intro D hD p q hp hq hpq hpD hqD
  have hDc : IsClosed D := by
    obtain ⟨S, hSf, rfl⟩ := hD
    exact hSf.isClosed_biUnion fun _ _ => isClosed_closure
  obtain ⟨M, t, hM, h1, h2, h3⟩ := exists_section_prescribed hX L hL hm s D hDc p q hp hq hpq hpD hqD
  refine ⟨zeroSetOf (tpow X L M) t, ?_, ?_, h2, h3⟩
  · exact isDivSet_zeroSetOf (tpow X L M) t (fun h => h2 (h ▸ Set.mem_univ p))
  · rw [← hs, h1]

end KLOS.Lsim

end
