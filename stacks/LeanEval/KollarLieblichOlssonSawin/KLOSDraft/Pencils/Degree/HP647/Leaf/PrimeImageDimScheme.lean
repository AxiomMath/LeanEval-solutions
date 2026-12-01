module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeVmap
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.KStrEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDivIdeal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsVanish
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Pencil
public import Mathlib.Order.KrullDimension

set_option maxSynthPendingDepth 3

/-!
# Ratios of sections of `𝒪(E)`: the open set `U` and the function `g = s / t`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

theorem coheight_genericPoint_eq_zero : Order.coheight (genericPoint X) = 0 := by
  have : genericPoint X = (⊤ : X) := rfl
  rw [this]; exact Order.coheight_top _

theorem genericPoint_notMem_supp (D : Div X) : genericPoint X ∉ D.supp := by
  intro h
  simp only [Div.supp, Set.mem_iUnion] at h
  obtain ⟨y, -, hy⟩ := h
  have h1 : closure {y.1} = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec X).def]
    exact closure_minimal (by simpa using hy) isClosed_closure
  have h2 : IsGenericPoint y.1 (⊤ : Set X) := h1
  have : y.1 = genericPoint X := ((genericPoint_spec X).eq h2).symm
  have := y.2
  rw [‹y.1 = _›, coheight_genericPoint_eq_zero] at this
  exact absurd this (by norm_num)

/-- Converse of `germ_mul_eq`. -/
theorem smul_res_eq [IsNormal X] (hc : IsConstantField X κ) (Mo : SheafModel S E)
    (U : X.Opens) (hη : genericPoint X ∈ U) (f₁ f₂ : L κ E) (g : Γ(X, U))
    (h : X.presheaf.germ U (genericPoint X) hη g * (f₁ : X.functionField) = (f₂ : X.functionField)) :
    g • Mo.M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Mo.e f₁) =
      Mo.M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Mo.e f₂) := by
  let ν : Γ(Mo.M, U) →ₗ[Γ(X, U)] Γ(OD E, U) := (Mo.isoOD.hom.val.app (op U)).hom
  let νi : Γ(OD E, U) →ₗ[Γ(X, U)] Γ(Mo.M, U) := (Mo.isoOD.inv.val.app (op U)).hom
  have h1 : ∀ m, νi (ν m) = m := fun m => by
    have := congrArg (fun h : Mo.M ⟶ Mo.M => (h.val.app (op U)).hom m) Mo.isoOD.hom_inv_id
    exact this
  have hinj : Function.Injective ν := fun a b hab => by rw [← h1 a, ← h1 b, hab]
  apply hinj
  erw [ν.map_smul]
  have e1 : ν (Mo.M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Mo.e f₁)) =
      odRes E (le_top : U ≤ ⊤) (odSectionsEquiv κ E hc f₁) := ν_res hc Mo U f₁
  have e2 : ν (Mo.M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Mo.e f₂)) =
      odRes E (le_top : U ≤ ⊤) (odSectionsEquiv κ E hc f₂) := ν_res hc Mo U f₂
  change g • ν _ = ν _
  rw [e1, e2]
  apply Subtype.ext
  have hne : (U : Set X).Nonempty := ⟨_, hη⟩
  haveI : Nonempty U := ⟨⟨_, hη⟩⟩
  erw [odSMul_val, odRes_val_of_nonempty E (le_top : U ≤ ⊤) hne,
    odRes_val_of_nonempty E (le_top : U ≤ ⊤) hne, odGerm_of_nonempty]
  exact h

theorem mem_nonvanishingLocus_iff_notMem_supp (Mo : SheafModel S E) {t : L κ E} (ht : t ≠ 0)
    (x : X) : x ∈ Stacks.Ample.nonvanishingLocus Mo.M (Mo.e t) ↔
      x ∉ (divisorOf (t : X.functionField) + E).supp := by
  rw [← Mo.mem_vanishAt_iff_mem_supp x ht, Mo.mem_vanishAt_iff]
  tauto

theorem eta_notMem_zeroLocus (Mo : SheafModel S E) {t : L κ E} (ht : t ≠ 0) :
    genericPoint X ∉ Bertini.zeroLocus Mo.M (Mo.e t) := by
  have h := Mo.support_eq t ht
  intro hmem
  apply genericPoint_notMem_supp (divisorOf (t : X.functionField) + E)
  rw [← h]
  exact hmem

theorem exists_isRatio [IsNormal X] (hc : IsConstantField X κ) (Mo : SheafModel S E)
    {t : L κ E} (ht : t ≠ 0) (s : L κ E) :
    Bertini.Jouanolou.IsRatio (L := Mo.M) (Mo.e t) (Mo.e s)
      ((s : X.functionField) / (t : X.functionField)) := by
  have ht0 : (t : X.functionField) ≠ 0 := fun h => ht (Subtype.ext h)
  have hopen : IsOpen (Stacks.Ample.nonvanishingLocus Mo.M (Mo.e t)) :=
    Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X Mo.M (Mo.e t)
  let U : X.Opens := ⟨_, hopen⟩
  have hη : genericPoint X ∈ U := by
    show genericPoint X ∈ Stacks.Ample.nonvanishingLocus Mo.M (Mo.e t)
    rw [mem_nonvanishingLocus_iff_notMem_supp Mo ht]
    exact genericPoint_notMem_supp _
  haveI : Nonempty U := ⟨⟨_, hη⟩⟩
  have hchart : E.IsChart U (t : X.functionField) := by
    refine ⟨ht0, fun Z hZ => ?_⟩
    have hZ' : Z.1 ∉ (divisorOf (t : X.functionField) + E).supp :=
      (mem_nonvanishingLocus_iff_notMem_supp Mo ht Z.1).1 hZ
    by_contra hne
    apply hZ'
    simp only [Div.supp, Set.mem_iUnion]
    refine ⟨Z, ?_, subset_closure rfl⟩
    simp only [Function.mem_support, Pi.add_apply, divisorOf]
    omega
  obtain ⟨g, hg⟩ := hchart.exists_section hc s
  refine ⟨U, hη, g, smul_res_eq hc Mo U hη t s g ?_, ?_⟩
  · have : X.presheaf.germ U (genericPoint X) hη g = X.germToFunctionField U g := rfl
    rw [this, hg]
    field_simp
  · exact hg

end KLOS.HP647.Leaf

end
