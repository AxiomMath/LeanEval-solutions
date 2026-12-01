module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ImageDimAmple.Wiring
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.RatioExists
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Ratio
public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.ValuationCenter
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic

set_option maxSynthPendingDepth 3

/-!
# Valuative argument: ratios in a valuation ring force the center into `X_t`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample Stacks.ProjectiveFromSections

universe u

namespace KLOS.Bertini.ImageDimAmple

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- The center of a valuation ring containing the ratios `s/t` lies in `X_t`. -/
theorem center_mem_nonvanishing [IsIntegral X] (V : LinSys f L) (hV : IsBaseFree V)
    {t : Stacks.Bertini.globalSections k f L} (ht : t ∈ V)
    (hη : genericPoint X ∉ zeroLocus L (t : Γ(L, ⊤)))
    (𝒱 : ValuationSubring X.functionField)
    (hS : ∀ τ ∈ ratios V (t : Γ(L, ⊤)), τ ∈ 𝒱) (x : X) (φ : X.presheaf.stalk x →+* 𝒱)
    (hloc : IsLocalHom φ)
    (hφ : ∀ a, (φ a : X.functionField) = algebraMap (X.presheaf.stalk x) X.functionField a) :
    x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X L (t : Γ(L, ⊤)) := by
  obtain ⟨s, hsV, hsx⟩ := hV x
  obtain ⟨y, hy⟩ := Red.exists_isRatio hη (s : Γ(L, ⊤))
  have hy𝒱 : y ∈ 𝒱 := hS y ⟨s, hsV, hy⟩
  obtain ⟨W, _, hxW, _, ⟨T⟩⟩ :=
    Stacks.AmpleTheory.exists_affineOpen_trivialization L (x := x) (U := ⊤) trivial
  have hηW : genericPoint X ∈ W := (genericPoint_specializes x).mem_open W.isOpen hxW
  set a := Stacks.NonvanishingOpen.trivTop T (s : Γ(L, ⊤)) with ha
  set c := Stacks.NonvanishingOpen.trivTop T (t : Γ(L, ⊤)) with hc
  have hsx' : x ∈ nonvanishingLocus L (s : Γ(L, ⊤)) := by
    by_contra h
    exact hsx ((Jouanolou.Ratio.mem_zeroLocus_iff (s : Γ(L, ⊤)) x).2 h)
  have hα : IsUnit ((X.presheaf.germ W x hxW).hom a) :=
    (Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit T _ hxW).1 hsx'
  obtain ⟨U, hU, g, hg, hgy⟩ := hy
  have key : y * (X.presheaf.germ W (genericPoint X) hηW).hom c =
      (X.presheaf.germ W (genericPoint X) hηW).hom a := by
    have hηW' : genericPoint X ∈ W ⊓ U := ⟨hηW, hU⟩
    have h1 := Jouanolou.Ratio.restrict_ratio (inf_le_right : W ⊓ U ≤ U) hg
    have h2 := congrArg (Stacks.NonvanishingOpen.triv T (homOfLE (inf_le_left : W ⊓ U ≤ W))) h1
    rw [Stacks.NonvanishingOpen.triv_smul] at h2
    have e1 : ∀ m : Γ(L, ⊤), Stacks.NonvanishingOpen.triv T (homOfLE (inf_le_left : W ⊓ U ≤ W))
        (resT (W ⊓ U) m) = resO (inf_le_left : W ⊓ U ≤ W)
          (Stacks.NonvanishingOpen.trivTop T m) := by
      intro m
      rw [← resM_resT (inf_le_left : W ⊓ U ≤ W) m]
      exact Stacks.NonvanishingOpen.triv_res T (𝟙 W) (homOfLE inf_le_left) (homOfLE inf_le_left) _
    erw [e1 (t : Γ(L, ⊤)), e1 (s : Γ(L, ⊤))] at h2
    have h3 := congrArg (X.presheaf.germ (W ⊓ U) (genericPoint X) hηW').hom h2
    rw [map_mul, Jouanolou.Ratio.germ_resO, Jouanolou.Ratio.germ_resO, Jouanolou.Ratio.germ_resO] at h3
    rw [hgy] at h3
    exact h3
  have hgerm : ∀ m : Γ(X, W), (X.presheaf.germ W (genericPoint X) hηW).hom m =
      algebraMap (X.presheaf.stalk x) X.functionField ((X.presheaf.germ W x hxW).hom m) :=
    fun m => (TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf (U := W) hxW
      (genericPoint_specializes x) m).symm
  rw [hgerm c, hgerm a] at key
  set ι := algebraMap (X.presheaf.stalk x) X.functionField with hι
  set α := (X.presheaf.germ W x hxW).hom a with hαdef
  set γ := (X.presheaf.germ W x hxW).hom c with hγdef
  obtain ⟨u, hu⟩ := hα
  let β : X.presheaf.stalk x := ↑u⁻¹ * γ
  have hγ : γ = α * β := by
    show γ = α * (↑u⁻¹ * γ)
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  have h1 : y * ι β = 1 := by
    have hne : ι α ≠ 0 := (IsUnit.map ι ⟨u, hu⟩).ne_zero
    apply mul_left_cancel₀ hne
    calc ι α * (y * ι β) = y * ι γ := by rw [mul_left_comm, ← map_mul ι α β, ← hγ]
      _ = ι α := key
      _ = ι α * 1 := (mul_one _).symm
  have hβ : IsUnit β := by
    have : IsUnit (φ β) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨y, hy𝒱⟩, Subtype.ext ?_⟩
      change ((φ β : 𝒱) : X.functionField) * y = 1
      rw [hφ, mul_comm]; exact h1
    exact IsLocalHom.map_nonunit β this
  have hγu : IsUnit γ := hγ ▸ (IsUnit.mul ⟨u, hu⟩ hβ)
  exact (Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit T _ hxW).2 hγu

theorem germ_mem_valuation [IsIntegral X] [IsProper f] (V : LinSys f L) (hV : IsBaseFree V)
    {t : Stacks.Bertini.globalSections k f L} (ht : t ∈ V)
    (hη : genericPoint X ∉ zeroLocus L (t : Γ(L, ⊤)))
    (𝒱 : ValuationSubring X.functionField)
    (hk : ∀ c : k, (letI := KLOS.functionFieldAlgebra f; algebraMap k X.functionField c) ∈ 𝒱)
    (hS : ∀ τ ∈ ratios V (t : Γ(L, ⊤)), τ ∈ 𝒱)
    (hηU : genericPoint X ∈ Stacks.NonvanishingOpen.nonvanishingOpen X L (t : Γ(L, ⊤)))
    (b : Γ(X, Stacks.NonvanishingOpen.nonvanishingOpen X L (t : Γ(L, ⊤)))) :
    (X.presheaf.germ _ (genericPoint X) hηU).hom b ∈ 𝒱 := by
  letI := KLOS.functionFieldAlgebra f
  have hk' : ∀ c : k, (fieldToStalk f (genericPoint X)).hom c ∈ 𝒱 := hk
  obtain ⟨x, φ, hloc, hφ⟩ :=
    Stacks.BombieriStepanov.exists_isLocalHom_stalk_valuationSubring f 𝒱 hk'
  have hxU : x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X L (t : Γ(L, ⊤)) :=
    center_mem_nonvanishing V hV ht hη 𝒱 hS x φ hloc hφ
  have hgerm : (X.presheaf.germ _ (genericPoint X) hηU).hom b =
      algebraMap (X.presheaf.stalk x) X.functionField ((X.presheaf.germ _ x hxU).hom b) := by
    have h := TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf (U := Stacks.NonvanishingOpen.nonvanishingOpen X L (t : Γ(L, ⊤))) hxU
      (genericPoint_specializes x) b
    exact h.symm
  rw [hgerm, ← hφ]
  exact (φ _).2

end KLOS.Bertini.ImageDimAmple

end
