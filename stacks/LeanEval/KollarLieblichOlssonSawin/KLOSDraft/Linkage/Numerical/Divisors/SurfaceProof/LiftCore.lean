module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Lift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftCore

set_option maxSynthPendingDepth 3

/-!
# Bertini II for `k·t + H⁰(I_W ⊗ N)` with base locus (generalisation of `IrredLift.core_bertini`)

The statements of `Curves/G/IrredLiftCore.lean` and `IrredLiftDim.lean` are adapted from a surface
with `W` a union of curves to: `X` of any dimension `≥ 2`, `W` arbitrary closed with `W ≠ X`,
`t` a section which is nonzero somewhere on `W` and nonvanishing at every codimension-one point
of `W` (mobility).  The proofs are those of `core_bertini` and `exists_vanishing_imageDimGE`
(credit: same repository, Curves/G).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample Stacks.Chow KLOS.Bertini Order

universe u

namespace KLOS.GProofs.IrredLift

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- **Core of the lift, general base locus.** -/
theorem core_bertini' [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] [CharZero k]
    (N : X.Modules) [IsInvertibleModule X N]
    [FiniteDimensional k (Stacks.Bertini.globalSections k f N)]
    (W : X.IdealSheafData)
    (hgen : ∀ x : X, x ∉ (W.support : Set X) → ∃ s ∈ Vvan f W N, x ∉ KLOS.Bertini.zeroLocus N s)
    (hdim : ImageDimGE 2 (Vvan f W N))
    (t : Γ(N, ⊤))
    (hmob : ∀ y : CodimOne X, y.1 ∈ (W.support : Set X) → y.1 ∉ KLOS.Bertini.zeroLocus N t)
    (hT : ∃ x ∈ (W.support : Set X), x ∉ KLOS.Bertini.zeroLocus N t) :
    ∃ u : Stacks.Bertini.globalSections k f N, u ∈ Vvan f W N ∧
      IsIrreducible (KLOS.Bertini.zeroLocus N (t + KLOS.Link.Lift.secA (f := f) u)) := by
  classical
  haveI : Infinite k := CharZero.infinite k
  let T : Stacks.Bertini.globalSections k f N := t
  let V : KLOS.Bertini.LinSys f N := Submodule.span k {T} ⊔ Vvan f W N
  have hTV : T ∈ V := Submodule.mem_sup_left (Submodule.mem_span_singleton_self T)
  have hVvan : Vvan f W N ≤ V := le_sup_right
  -- mobility
  have hmobV : IsMobile V := by
    intro y
    by_cases hy : y.1 ∈ (W.support : Set X)
    · exact ⟨T, hTV, hmob y hy⟩
    · obtain ⟨s, hs, hsy⟩ := hgen y.1 hy
      exact ⟨s, hVvan hs, hsy⟩
  have hB := bertini_irreducible f V hmobV (imageDimGE_mono hVvan hdim)
  -- T is not in `Vvan`
  have hTnot : T ∉ Vvan f W N := fun h => by
    obtain ⟨x, hxW, hxt⟩ := hT
    exact hxt (support_subset_zeroLocus_of_mem_Vvan N W T h hxW)
  let Vv : Submodule k V := (Vvan f W N).comap V.subtype
  have hTVv : (⟨T, hTV⟩ : V) ∉ Vv := hTnot
  obtain ⟨φ, hφT, hφK⟩ := Submodule.exists_le_ker_of_notMem hTVv
  have hφ0 : φ ≠ 0 := fun h => hφT (by simp [h])
  have hC2 := isGeneral_linear_ne_zero φ hφ0
  obtain ⟨s, hs1', hs2'⟩ := (hB.and hC2).exists
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 s.2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hsa : s = a • (⟨T, hTV⟩ : V) + ⟨z, hVvan hz⟩ := Subtype.ext hyz.symm
  have hzV : (⟨z, hVvan hz⟩ : V) ∈ Vv := hz
  have ha : a ≠ 0 := by
    intro ha0
    apply hs2'
    rw [hsa, ha0, zero_smul, zero_add]
    exact hφK hzV
  let u : Stacks.Bertini.globalSections k f N := a⁻¹ • z
  have hu : u ∈ Vvan f W N := Submodule.smul_mem _ _ hz
  have hs_eq : a⁻¹ • (s : Stacks.Bertini.globalSections k f N) = T + u := by
    rw [← hyz]
    simp [u, smul_add, smul_smul, inv_mul_cancel₀ ha]
  have hloc : KLOS.Bertini.zeroLocus N (KLOS.Link.Lift.secA (f := f)
      (a⁻¹ • (s : Stacks.Bertini.globalSections k f N))) = locus s :=
    KLOS.Link.Lift.zeroLocus_smul (f := f) N a⁻¹ (inv_ne_zero ha) s
  refine ⟨u, hu, ?_⟩
  have : KLOS.Link.Lift.secA (f := f) (a⁻¹ • (s : Stacks.Bertini.globalSections k f N)) =
      t + KLOS.Link.Lift.secA (f := f) u := by rw [hs_eq]; rfl
  rw [← this, hloc]
  exact hs1'

/-- **Image dimension of `H⁰(I_W ⊗ L^M)`** (book 8.9.5: multiply a base point free ample system by
a fixed section vanishing on `W`). -/
theorem exists_vanishing_imageDimGE' [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]
    [CharZero k] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hdim : ((2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (hLa : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData)
    (hW : (W.support : Set X) ≠ Set.univ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ImageDimGE 2 (Vvan f W (Nt L M)) := by
  haveI : Stacks.Ample.IsInvertibleModule X L := inferInstance
  have hA : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hLa
  obtain ⟨Mg, hMg⟩ := exists_vanishing_generated_pow (f := f) L hA ⊤
  obtain ⟨Ma, hMa⟩ := exists_vanishing_generated (f := f) L hLa W
  refine ⟨max Mg 1 + Ma, fun M hM => ?_⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = max Mg 1 + M' := ⟨M - max Mg 1, by omega⟩
  set M₀ := max Mg 1 with hM₀
  have hM₀1 : 1 ≤ M₀ := le_max_right _ _
  have hMa' : Ma ≤ M' := by omega
  let A := Stacks.Ample.tensorPowModule X L (M₀ : ℤ)
  let B := Stacks.Ample.tensorPowModule X L (M' : ℤ)
  haveI : Stacks.Ample.IsInvertibleModule X A := inferInstance
  haveI : Stacks.Ample.IsInvertibleModule X B := inferInstance
  haveI : Stacks.Ample.IsInvertibleModule X (Nt L (M₀ + M')) :=
    Stacks.SheafOfModules.Invertible.tensorPower_isInvertible _ _ _ _
  have hAamp : Scheme.Modules.IsAmple X A :=
    Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple X A
      (Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple L M₀ hM₀1 hA)
  have hbf : IsBaseFree (⊤ : KLOS.Bertini.LinSys f A) := fun x => by
    obtain ⟨s, _, hsx⟩ := hMg M₀ (le_max_left _ _) x (by simp)
    exact ⟨s, Submodule.mem_top, hsx⟩
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f A) :=
    finiteDimensional_globalSections A
  have hAdim : ImageDimGE 2 (⊤ : KLOS.Bertini.LinSys f A) := imageDimGE_of_ample f hAamp ⊤ hbf 2 hdim
  have hη := genericPoint_notMem_support W hW
  obtain ⟨aN, haN, haNη⟩ := hMa M' hMa' (genericPoint X) hη
  let e' : Nt L M' ≅ B := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (M' : ℤ)
  let a : Γ(B, ⊤) := Scheme.Modules.Hom.app e'.hom ⊤ (aN : Γ(Nt L M', ⊤))
  have hZa : zeroSchemeOfSection X B a = zeroSchemeOfSection X (Nt L M') aN :=
    (zeroScheme_eq_of_iso e' rfl).symm
  have hZaW : zeroSchemeOfSection X B a ≤ W := hZa ▸ (mem_Vvan_iff_le (Nt L M') W aN).1 haN
  have hb : genericPoint X ∉ KLOS.Bertini.zeroLocus B a := by
    show _ ∉ (zeroSchemeOfSection X B a).support
    rw [hZa]; exact haNη
  let φ : Stacks.Divisors.tensorModules A B ≅ Nt L (M₀ + M') :=
    Stacks.Ample.tensorPowModuleAddIso X L (M₀ : ℤ) (M' : ℤ) ≪≫
      eqToIso (congrArg (Stacks.Ample.tensorPowModule X L) (Nat.cast_add M₀ M').symm) ≪≫
      (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L ((M₀ + M' : ℕ) : ℤ)).symm
  refine imageDimGE_of_tensor φ a hb hAdim ?_
  intro s _
  have hle : Stacks.Divisors.zeroScheme X (Stacks.Divisors.tensorModules A B)
      (Stacks.Divisors.tensorSection A B ⊤ (s : Γ(A, ⊤)) a) ≤ W :=
    (Stacks.Divisors.zeroScheme_tensorSection_le_right A B (s : Γ(A, ⊤)) a).trans hZaW
  have h0 : pullbackGlobalSections W.subschemeι (Stacks.Divisors.tensorModules A B)
      (Stacks.Divisors.tensorSection A B ⊤ (s : Γ(A, ⊤)) a) = 0 := by
    rw [Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker,
      Scheme.IdealSheafData.ker_subschemeι]
    exact hle
  exact (Stacks.Divisors.pullbackGlobalSections_iso_eq_zero_iff W.subschemeι φ _).2 h0

end KLOS.GProofs.IrredLift

end
