module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCiXCm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Smooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The scheme-theoretic complete intersection is reduced for general sections

`ci_ker_general` follows from Bertini's theorem for normality (`bertini_normal_ci`, applied to the
normal variety `X` itself): for general `s'`, the scheme-theoretic complete intersection
`V(s'_1,…,s'_c)` is normal, in particular reduced; a reduced closed subscheme with underlying set
`range ι` has ideal sheaf `ι.ker`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense.KerNormal

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

section KerLemmas

variable {Zs : Scheme.{u}} (ι : Zs ⟶ X) [IsClosedImmersion ι]

theorem ker_radical_eq [IsReduced Zs] : ι.ker.radical = ι.ker := by
  refine le_antisymm (fun U a ha => ?_) (Scheme.IdealSheafData.le_radical _)
  rw [Scheme.Hom.ker_apply]
  obtain ⟨N, hN⟩ := ha
  rw [Scheme.Hom.ker_apply] at hN
  rw [RingHom.mem_ker] at hN ⊢
  rw [map_pow] at hN
  exact IsReduced.eq_zero _ ⟨N, hN⟩

theorem support_ker_eq_range : (ι.ker.support : Set X) = Set.range ι := by
  rw [Scheme.Hom.support_ker]
  exact ι.isClosedEmbedding.isClosed_range.closure_eq

theorem ker_eq_radical_of_support [IsReduced Zs] (I : X.IdealSheafData)
    (hI : (I.support : Set X) = Set.range ι) : ι.ker = I.radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← ker_radical_eq ι,
    ← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1
  apply TopologicalSpace.Closeds.ext
  rw [hI, support_ker_eq_range]

end KerLemmas

theorem isNormal_of_isIso' {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsIso g] [hZ : IsNormal Z] :
    IsNormal Y := by
  haveI : IsOpenImmersion g := inferInstance
  refine ⟨fun y => ?_, fun y => ?_⟩
  · haveI : IsIso (g.stalkMap y) := ((IsOpenImmersion.iff_isIso_stalkMap (f := g)).1 inferInstance).2 y
    let e := (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv
    haveI := hZ.stalk_isDomain (g y)
    exact e.symm.toMulEquiv.isDomain _
  · haveI : IsIso (g.stalkMap y) := ((IsOpenImmersion.iff_isIso_stalkMap (f := g)).1 inferInstance).2 y
    let e := (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv
    haveI := hZ.stalk_normal (g y)
    exact IsIntegrallyClosed.of_equiv e

/-- **Bridge** from `IsGeneral` on a product of full spaces of global sections to `IsGeneric`. -/
theorem isGeneric_of_isGeneral {c : ℕ} (L : Fin c → X.Modules)
    [∀ i, FiniteDimensional k (Stacks.Bertini.globalSections k f (L i))]
    (Q : (∀ i, Γ(L i, ⊤)) → Prop)
    (h : KLOS.Bertini.IsGeneral (k := k) (V := ∀ i, (⊤ : KLOS.Bertini.LinSys f (L i)))
      (fun t => Q (fun i => (t i : Stacks.Bertini.globalSections k f (L i))))) :
    IsGeneric f L {s | Q s} := by
  classical
  obtain ⟨F, hF, hQ⟩ := h
  let W : ∀ i, KLOS.Bertini.LinSys f (L i) := fun _ => ⊤
  let n : Fin c → ℕ := fun i => Module.finrank k (W i)
  obtain ⟨G, hG, hGe⟩ := KLOS.Bertini.exists_poly_of_basis
    (Pi.basis (fun i => Module.finBasis k (W i))) (Module.finBasis k (∀ i, W i)) F hF
  let b : ∀ i, letI := kModule f (L i); Module.Basis (Fin (n i)) k Γ(L i, ⊤) :=
    fun i => by
      letI := kModule f (L i)
      exact (Module.finBasis k (W i)).map
        (Submodule.topEquiv (R := k) (M := Stacks.Bertini.globalSections k f (L i)))
  refine ⟨n, b, G, hG, fun s hs => ?_⟩
  let t : ∀ i, W i := fun i => ⟨s i, trivial⟩
  have hcoord : (fun ij : Σ i, Fin (n i) =>
      letI := kModule f (L ij.1); (b ij.1).repr (s ij.1) ij.2) =
      ⇑((Pi.basis (fun i => Module.finBasis k (W i))).repr t) := by
    funext ij
    rw [Pi.basis_repr]
    rfl
  rw [hcoord, hGe t] at hs
  exact hQ t hs

/-- **Bertini for normality of general complete intersections** (book 10.1.2, applied to the
normal variety `X`): for `m'ⱼ ≫ 0` and general `s'`, the scheme-theoretic complete intersection
`cut ⊥ L s'` is normal. -/
theorem normal_cut_general [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) :
    ∃ M : ℕ, ∀ (c : ℕ) (m' : Fin c → ℕ), (∀ i, M ≤ m' i) →
      IsGeneric f (fun j : Fin c => tpow X A (m' j))
        {s | IsNormal (KLOS.Bertini.cut ⊥ (fun j : Fin c => tpow X A (m' j)) s).subscheme} := by
  haveI := hX.charZero
  haveI := hX.isProper
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : QuasiCompact f := inferInstance
  haveI : IsNormal X := KLOS.isNormal_of_isNormalScheme hX.normal
  obtain ⟨M₀, hM₀⟩ := KLOS.Serre.exists_nv_of_mem_sectionsVanishingOn f A hA ∅ isClosed_empty
  refine ⟨M₀, fun c m' hm' => ?_⟩
  let L : Fin c → X.Modules := fun j => tpow X A (m' j)
  haveI hinv : ∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i) := fun i =>
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tpow X A (m' i)))
  haveI hinv' : ∀ i, Stacks.Ample.IsInvertibleModule X (L i) := fun i => inferInstance
  haveI hFD : ∀ i, FiniteDimensional k (Stacks.Bertini.globalSections k f (L i)) :=
    fun i => Cm.finiteDimensional_sections_tpow hX A (m' i)
  let V : ∀ i, KLOS.Bertini.LinSys f (L i) := fun _ => ⊤
  haveI : ∀ i, FiniteDimensional k (V i) := fun i => inferInstance
  have hV : ∀ i, KLOS.Bertini.IsBaseFree (V i) := by
    intro i x
    obtain ⟨s, -, hs⟩ := hM₀ (m' i) (hm' i) x (by simp)
    refine ⟨s, trivial, ?_⟩
    show x ∉ (Stacks.Chow.zeroSchemeOfSection X (L i) s).support
    rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme X (L i) s]
    exact (AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme (L i) s x).1 hs
  haveI : IsIso (⊥ : X.IdealSheafData).subschemeι := inferInstance
  have hbot : IsNormal (⊥ : X.IdealSheafData).subscheme :=
    isNormal_of_isIso' (⊥ : X.IdealSheafData).subschemeι
  have h := KLOS.Bertini.bertini_normal_ci f L V hV ⊥ hbot
  exact isGeneric_of_isGeneral L _ h

theorem radical_eq_of_isReduced_subscheme (I : X.IdealSheafData) [IsReduced I.subscheme] :
    I.radical = I := by
  have h := ker_radical_eq (X := X) I.subschemeι
  rwa [Scheme.IdealSheafData.ker_subschemeι] at h

theorem cut_bot_eq_ciIdeal {c : ℕ} [IsIntegral X] [IsLocallyNoetherian X] (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m' : Fin c → ℕ)
    (s : ∀ j, Γ(tpow X A (m' j), ⊤)) :
    KLOS.Bertini.cut ⊥ (fun j : Fin c => tpow X A (m' j)) s = ciIdeal A m' s := by
  haveI hinv : ∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tpow X A (m' i)) :=
    fun i => inferInstance
  unfold KLOS.Bertini.cut ciIdeal
  rw [bot_sup_eq, Finset.sup_univ_eq_iSup]
  refine iSup_congr fun j => ?_
  exact Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme X (tpow X A (m' j)) (s j)

theorem ciIdeal_support [IsIntegral X] [IsLocallyNoetherian X] {c : ℕ} (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m' : Fin c → ℕ)
    (s' : ∀ j, Γ(tpow X A (m' j), ⊤)) : ((ciIdeal A m' s').support : Set X) =
    ciSet (fun j : Fin c => tpow X A (m' j)) s' := by
  unfold ciIdeal ciSet
  rw [Scheme.IdealSheafData.support_iSup]
  ext x
  simp only [TopologicalSpace.Closeds.coe_iInf, Set.mem_iInter]
  refine forall_congr' fun j => ?_
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme
    (tpow X A (m' j)) (s' j) x
  simp only [zeroSetOf, Set.mem_compl_iff, this, not_not]
  rfl

/-- **`ι.ker = ciIdeal` for general `s'`** (Bertini for normality, applied to `X`). -/
theorem ker_general [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) :
    ∃ M : ℕ, ∀ (c : ℕ) (m' : Fin c → ℕ), (∀ i, M ≤ m' i) →
      ∃ G : Set (∀ j : Fin c, Γ(tpow X A (m' j), ⊤)),
        IsGeneric f (fun j : Fin c => tpow X A (m' j)) G ∧
        ∀ s' ∈ G, ∀ (Zs : Scheme.{u}) (_ : IsIntegral Zs) (_ : IsLocallyNoetherian Zs)
          (ι : Zs ⟶ X) (_ : IsClosedImmersion ι),
          Set.range ι = ciSet (fun j : Fin c => tpow X A (m' j)) s' →
          ι.ker = ciIdeal A m' s' := by
  obtain ⟨M, hM⟩ := normal_cut_general hX A hA
  refine ⟨M, fun c m' hm' => ⟨_, hM c m' hm', ?_⟩⟩
  intro s' hs' Zs hZi hZn ι hι hrange
  have hs'' : IsNormal (ciIdeal A m' s').subscheme := by
    rw [← cut_bot_eq_ciIdeal A m' s']; exact hs'
  haveI := hs''
  haveI : ∀ x, IsDomain ((ciIdeal A m' s').subscheme.presheaf.stalk x) :=
    fun x => IsNormal.stalk_isDomain x
  haveI : IsReduced (ciIdeal A m' s').subscheme := isReduced_of_isReduced_stalk _
  have hsupp : ((ciIdeal A m' s').support : Set X) = Set.range ι := by
    rw [ciIdeal_support, hrange]
  have := ker_eq_radical_of_support ι (ciIdeal A m' s') hsupp
  rwa [radical_eq_of_isReduced_subscheme] at this

end KLOS.Lsim.Dense.KerNormal

end
