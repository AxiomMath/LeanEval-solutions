module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODMul

set_option maxSynthPendingDepth 3

/-!
# `𝒪(E)` is invertible, and `𝒪(E) ⊗ 𝒪(E') ≅ 𝒪(E + E')` (statements; W-ample-fd)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- `𝒪(E) ⊗ 𝒪(E') ≅ 𝒪(E + E')`. -/
theorem OD_tensor {E E' : Div X} (hE : E.IsLocPrincipal) (hE' : E'.IsLocPrincipal) :
    Nonempty ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
          ((Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).obj
        (OD E)).obj (OD E')) ≅ OD (E + E')) := by
  let θ := PresheafOfModules.ofBilinear (odMulBilinear E E')
  have hloc := locallyBijective_of_local
    ((PresheafOfModules.toPresheaf _).map θ) (fun x => by
      obtain ⟨U₁, hx₁, g, hg0, hg⟩ := hE x
      obtain ⟨U₂, hx₂, g', hg0', hg'⟩ := hE' x
      refine ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, fun V hV => ?_⟩
      exact odTensor_bijective (U := U₁ ⊓ U₂) ⟨x, hx₁, hx₂⟩
        (fun Z hZ => hg Z hZ.1) (fun Z hZ => hg' Z hZ.2) hg0 hg0' hV)
  have h := isIso_sheafificationHomEquiv_symm
    (X := X) _ (OD (E + E')) θ (hinj := hloc.1) (hsurj := hloc.2)
  exact ⟨@asIso _ _ _ _ _ h⟩

/-- `𝒪_X ≅ 𝒪(0)`. -/
def odUnitIso : SheafOfModules.unit X.ringCatSheaf ≅ OD (0 : Div X) := by
  have hU : ((⊤ : X.Opens) : Set X).Nonempty := ⟨genericPoint X, trivial⟩
  have hg : ∀ Z : CodimOne X, Z.1 ∈ (⊤ : X.Opens) → (0 : Div X) Z + X.ord (1 : X.functionField) Z.1 = 0 :=
    fun Z _ => by simp [ord_one]
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V => ?_) ?_)
  · exact LinearEquiv.toModuleIso (odTrivEquiv (0 : Div X) hU hg one_ne_zero (le_top : V.unop ≤ ⊤))
  · intro V W f
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact odTriv_res (0 : Div X) hU hg one_ne_zero (le_top : V.unop ≤ ⊤) (leOfHom f.unop) a

theorem Div.IsLocPrincipal.zero : (0 : Div X).IsLocPrincipal := fun x =>
  ⟨⊤, trivial, 1, one_ne_zero, fun Z _ => by simp [ord_one]⟩

theorem Div.IsLocPrincipal.add {E E' : Div X} (hE : E.IsLocPrincipal) (hE' : E'.IsLocPrincipal) :
    (E + E').IsLocPrincipal := fun x => by
  obtain ⟨U₁, hx₁, g, hg0, hg⟩ := hE x
  obtain ⟨U₂, hx₂, g', hg0', hg'⟩ := hE' x
  exact ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, g * g', mul_ne_zero hg0 hg0',
    odGen_prod (fun Z hZ => hg Z hZ.1) (fun Z hZ => hg' Z hZ.2) hg0 hg0'⟩

theorem Div.IsLocPrincipal.nsmul {E : Div X} (hE : E.IsLocPrincipal) (m : ℕ) :
    (m • E).IsLocPrincipal := by
  induction m with
  | zero => simpa using Div.IsLocPrincipal.zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hE

open Stacks.Ample in
/-- `𝒪(E)^{⊗ m} ≅ 𝒪(m E)`. -/
theorem OD_tensorPow {E : Div X} (hE : E.IsLocPrincipal) (m : ℕ) :
    haveI := OD_isInvertibleModule hE
    Nonempty (Stacks.Ample.tensorPowModule X (OD E) (m : ℤ) ≅ OD (m • E)) := by
  haveI := OD_isInvertibleModule hE
  induction m with
  | zero =>
    rw [zero_smul]
    exact ⟨tensorPowModuleZeroIso X (OD E) ≪≫ odUnitIso⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨t⟩ := OD_tensor (hE.nsmul n) hE
    have hc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
    rw [hc, succ_nsmul]
    refine ⟨(tensorPowModuleAddIso X (OD E) n 1).symm ≪≫ ?_⟩
    exact ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso e).app _ ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso (tensorPowModuleOneIso X (OD E)) ≪≫ t

end KLOS

end
