module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Detect
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.GenericAvoid
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AmpleCritSec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.SimProofs.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Ample

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A detecting divisor avoiding two points (helpers for `Recog.lean`, 8.5.15 ⇐)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- For `m ≫ 0` some section of `L^m` does not vanish at `p` (`q ≠ p` closed). -/
theorem exists_nonvanishing_tpow (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (p q : X) (hq : IsClosed ({q} : Set X)) (hpq : p ≠ q) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ s : Γ(tpow X L m, ⊤),
      p ∈ Stacks.Ample.nonvanishingLocus (tpow X L m) s := by
  haveI : Stacks.Ample.IsInvertibleModule X L :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L)
  haveI := hX.isProper
  have hL' : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL
  obtain ⟨m₀, hm₀⟩ := Gen.exists_section_vanishing_nonvanishing f
    (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨{q}, hq⟩) L hL'
  refine ⟨m₀, fun m hm => ?_⟩
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨{q}, hq⟩).support : Set X) =
      {q} := by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨s, -, hs⟩ := hm₀ m hm p (by
    rw [← SetLike.mem_coe, hsupp]; exact hpq)
  refine ⟨(Gen.tpowIso L m).inv.app ⊤ s, ?_⟩
  have ht' : Stacks.Ample.nonvanishingLocus (tpow X L m) ((Gen.tpowIso L m).inv.app ⊤ s) =
      Stacks.Ample.nonvanishingLocus _ s :=
    Stacks.Ample.nonvanishingLocus_congr (Gen.tpowIso L m).symm s
  rw [ht']
  exact hs

/-- A divisor set detecting linear similarity to `x` and avoiding two given closed points. -/
theorem exists_detecting_avoiding [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f) (hn3 : 3 ≤ topologicalKrullDim X)
    (x : CodimOne X) (p q : X) (hp : IsClosed ({p} : Set X)) (hq : IsClosed ({q} : Set X))
    (hpq : p ≠ q) :
    ∃ Z : Set X, IsDivSet X Z ∧ DetectsLinSim Z x ∧ p ∉ Z ∧ q ∉ Z := by
  haveI := hX.isProper
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  obtain ⟨n, hn⟩ := exists_natCast_krullDim hX
  obtain ⟨A, hAinv, hA⟩ := DegFacts.exists_isAmple' hX
  have hcn : 1 + 2 ≤ n := by
    rw [hn] at hn3
    exact_mod_cast hn3
  obtain ⟨a, ha, M, hM⟩ := exists_generic_ci_detects hX n hn A hA 1 le_rfl hcn {x}
  obtain ⟨m₁, hm₁⟩ := exists_nonvanishing_tpow hX A hA p q hq hpq
  obtain ⟨m₂, hm₂⟩ := exists_nonvanishing_tpow hX A hA q p hp hpq.symm
  set B : ℕ := max M (max m₁ m₂) with hB
  set m : ℕ := a * B with hm
  have hBm : B ≤ m := Nat.le_mul_of_pos_left B ha
  have hS := hM (fun _ => m) (fun _ => ⟨le_trans (le_max_left _ _) hBm, Dvd.intro _ rfl⟩)
  have hfd : letI := kModule f (tpow X A m); FiniteDimensional k Γ(tpow X A m, ⊤) :=
    finiteDimensional_sections f hX A m
  have hTp := isGeneric_notMem_zeroSetOf (f := f) (tpow X A m) hfd p
    (hm₁ m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBm))
  have hTq := isGeneric_notMem_zeroSetOf (f := f) (tpow X A m) hfd q
    (hm₂ m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hBm))
  obtain ⟨s, ⟨hs2, hs3⟩, hs1⟩ := Lsim.IsGeneric.inter_zdense_nonempty (hTp.inter hTq) hS
  have hZ : ciSet (fun i : Fin 1 => tpow X A m) s = zeroSetOf (tpow X A m) (s 0) := by
    unfold ciSet
    ext y
    simp only [Set.mem_iInter, Fin.forall_fin_one]
  refine ⟨ciSet (fun i : Fin 1 => tpow X A m) s, ?_, hs1.2.2 x (Finset.mem_singleton_self x), ?_, ?_⟩
  · rw [hZ]
    exact isDivSet_zeroSetOf (tpow X A m) (s 0) (fun h => hs2 (h ▸ Set.mem_univ p))
  · rw [hZ]; exact hs2
  · rw [hZ]; exact hs3

end KLOS.Lsim

end
