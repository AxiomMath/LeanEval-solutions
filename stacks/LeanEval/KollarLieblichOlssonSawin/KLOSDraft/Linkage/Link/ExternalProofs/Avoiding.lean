module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Sections
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.SimProofs.Vanishing
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.VanishAt
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# `exists_inQL_avoiding` (book 10.1.16 for the system `H⁰(L^m)`)

For `m ≫ 0` the full linear system `V = H⁰(X, L^m)` is mobile of image dimension `≥ 2`
(`dim X ≥ 3`); by Bertini irreducibility, irreducibility of `Z(s)` and avoiding the finitely many
hyperplanes `{s | s(q) = 0}` (`q ∈ S ∪ {η}`) are simultaneously general.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.ExternalProofs

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

theorem exists_inQL_avoiding_aux {n r : ℕ} (h : Hr X k f n r) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) (S : Set X) (hS : S.Finite) :
    ∃ H : CodimOne X, InQL L H ∧ Disjoint (PD H) S := by
  have hX := h.np
  haveI := hX.charZero
  haveI := hX.irreducible
  haveI := hX.isProper
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f (Y := Spec (.of k))
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  have hn3 : 3 ≤ topologicalKrullDim X := by
    have h1 := h.lt; have h2 := h.adm; rw [h.dim]
    have : 3 ≤ n := by rcases h2 with rfl | ⟨rfl, -⟩ <;> omega
    exact_mod_cast this
  have hn2 : 2 ≤ topologicalKrullDim X := le_trans (by norm_num) hn3
  haveI hinv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L :=
    (inferInstance : IsInvertibleModule X L)
  have hLs : Scheme.Modules.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).1 hL
  obtain ⟨M₁, hM₁⟩ := Serre.exists_nv_of_mem_sectionsVanishingOn f L hLs ∅ isClosed_empty
  obtain ⟨M₂, hM₂⟩ := Serre.exists_imageDimGE_sectionsVanishingOn hX hn2 L hLs ∅ isClosed_empty
    (by simp)
  set m := max 1 (max M₁ M₂) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmM₁ : M₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmM₂ : M₂ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tpow X L m) :=
    Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower _ _ _ _
  haveI : Stacks.Ample.IsInvertibleModule X (tpow X L m) := inferInstance
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f (tpow X L m)) :=
    Serre.finiteDimensional_globalSections_invertible f _
  let V : Bertini.LinSys f (tpow X L m) := ⊤
  haveI : FiniteDimensional k V := inferInstance
  -- generation at every point
  have hgen : ∀ x : X, ∃ s : V, x ∈ Stacks.Ample.nonvanishingLocus (tpow X L m)
      (show Γ(tpow X L m, ⊤) from (s : Stacks.Bertini.globalSections k f (tpow X L m))) := by
    intro x
    obtain ⟨κ, -, hκ⟩ := hM₁ m hmM₁ x (by simp)
    exact ⟨⟨κ, Submodule.mem_top⟩, hκ⟩
  have hmob : Bertini.IsMobile V := fun y => by
    obtain ⟨s, hs⟩ := hgen y.1
    refine ⟨s, s.2, ?_⟩
    exact fun hz => ((Bertini.Red.mem_zeroLocus_iff_notMem _ _).1 hz) hs
  have himg : Bertini.ImageDimGE 2 V :=
    Serre.imageDimGE_mono le_top (hM₂ m hmM₂)
  have hB := Bertini.bertini_irreducible f V hmob himg
  -- avoiding the points of `S ∪ {η}`
  set T : Set X := insert (genericPoint X) S with hT
  have hTfin : T.Finite := hS.insert _
  let K : X → Submodule k V := fun q =>
    (Bertini.Red.vanishAt (k := k) f (L := tpow X L m) q).comap V.subtype
  have hK : ∀ q : T, Bertini.IsGeneral (k := k) (V := V) (fun s => s ∉ K q.1) := fun q => by
    refine Bertini.S16.isGeneral_notMem_of_ne_top _ fun htop => ?_
    obtain ⟨s, hs⟩ := hgen q.1
    have : s ∈ K q.1 := htop ▸ Submodule.mem_top
    exact this hs
  haveI : Finite T := hTfin.to_subtype
  have hA : Bertini.IsGeneral (k := k) (V := V) (fun s => ∀ q : T, s ∉ K q.1) :=
    Bertini.IsGeneral.forall_finite hK
  have hG := hB.and hA
  obtain ⟨s, hirr, hcs⟩ := hG.exists
  have hs0 : Bertini.sec s ≠ 0 := fun h0 => by
    have : s = 0 := Subtype.ext h0
    exact hcs ⟨genericPoint X, Set.mem_insert _ _⟩ (by rw [this]; exact (K _).zero_mem)
  have hirr' : IsIrreducible (zeroSetOf (tpow X L m) (Bertini.sec s)) := by
    rw [← Lsim.zeroLocus_eq_zeroSetOf]; exact hirr
  obtain ⟨y, hy⟩ := Lsim.exists_eq_closure_of_isDivSet_of_isIrreducible
    (isDivSet_zeroSetOf _ (Bertini.sec s) (Lsim.zeroSetOf_ne_univ_of_ne_zero _ _ hs0)) hirr'
  refine ⟨y, ⟨m, by omega, ?_⟩, ?_⟩
  · let e := Stacks.PowerFamilyBridge.tensorPowerModuleIso X L (m : ℤ)
    refine ⟨e.hom.app ⊤ (Bertini.sec s), ?_⟩
    rw [Stacks.Ample.nonvanishingLocus_congr e (Bertini.sec s)]
    exact hy
  · rw [Set.disjoint_right]
    intro q hq hqy
    have hqT : q ∈ T := Set.mem_insert_of_mem _ hq
    have h1 := hcs ⟨q, hqT⟩
    apply h1
    have : q ∈ zeroSetOf (tpow X L m) (Bertini.sec s) := by rw [hy]; exact hqy
    exact this

end KLOS.Link.ExternalProofs

end
