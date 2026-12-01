module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftExternal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftMul
public import StacksFrontier.AlgebraicGeometry.AmplePowers.TensorPowerAmple
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Image dimension of the system of sections vanishing on `W` (GB)

For `M = M₀ + M'` with `L^{M₀}` ample and base point free and `a ∈ H⁰(I_W ⊗ L^{M'})` nonzero at
the generic point, multiplication by `a` carries `Γ(L^{M₀})` (image dimension `≥ 2` by
`Bertini.imageDimGE_of_ample`) into the sections of `L^M` vanishing on `W`, without changing ratios.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow KLOS.Bertini KLOS

universe u

namespace KLOS.GProofs.IrredLift

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem genericPoint_notMem_support (W : X.IdealSheafData) (hW : (W.support : Set X) ≠ Set.univ) :
    genericPoint X ∉ (W.support : Set X) := by
  intro hη
  apply hW
  refine Set.eq_univ_of_univ_subset ?_
  rw [← (genericPoint_spec X).def]
  exact closure_minimal (Set.singleton_subset_iff.2 hη) W.support.isClosed

/-- **Image dimension of `H⁰(I_W ⊗ L^M)`** (book 8.9.5: multiply a base point free ample system by
a fixed section vanishing on `W`). -/
theorem exists_vanishing_imageDimGE (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hX : NPVar X k f)
    (hdim : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (hLa : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData)
    (hW : (W.support : Set X) ≠ Set.univ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ImageDimGE 2 (Vvan f W (Nt L M)) := by
  haveI := hX.charZero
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
  have hbf : IsBaseFree (⊤ : LinSys f A) := fun x => by
    obtain ⟨s, _, hsx⟩ := hMg M₀ (le_max_left _ _) x (by simp)
    exact ⟨s, Submodule.mem_top, hsx⟩
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f A) :=
    finiteDimensional_globalSections A
  have hAdim : ImageDimGE 2 (⊤ : LinSys f A) := imageDimGE_of_ample f hAamp ⊤ hbf 2 hdim.ge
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
