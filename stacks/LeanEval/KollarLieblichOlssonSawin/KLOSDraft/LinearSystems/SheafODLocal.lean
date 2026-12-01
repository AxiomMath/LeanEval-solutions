module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODMod

set_option maxSynthPendingDepth 3

/-!
# Local triviality of `𝒪(D)`

If `D = -div g` on an open `U`, then `a ↦ a · g` identifies `Γ(X, V)` with `𝒪(D)(V)` for `V ≤ U`
(Hartogs), compatibly with restriction.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (D : Div X)

section
variable {U : X.Opens} (hU : (U : Set X).Nonempty) {g : X.functionField}
  (hg : ∀ Z : CodimOne X, Z.1 ∈ U → D Z + X.ord g Z.1 = 0)
include hg

/-- The generator `g` of `𝒪(D)(U)`. -/
def odGen : odGroup D U :=
  ⟨g, Or.inr ⟨hU, fun Z hZ => by have := hg Z hZ; omega⟩⟩

end

variable {U : X.Opens} (hU : (U : Set X).Nonempty) {g : X.functionField}
  (hg : ∀ Z : CodimOne X, Z.1 ∈ U → D Z + X.ord g Z.1 = 0)

/-- `a ↦ a · g` on `V ≤ U`. -/
def odTriv {V : X.Opens} (hV : V ≤ U) : Γ(X, V) →ₗ[Γ(X, V)] odGroup D V :=
  LinearMap.toSpanSingleton _ _ (odRes D hV (odGen D hU hg))

theorem odTriv_apply {V : X.Opens} (hV : V ≤ U) (a : Γ(X, V)) :
    odTriv D hU hg hV a = a • odRes D hV (odGen D hU hg) := rfl

theorem odTriv_bijective (hg0 : g ≠ 0) {V : X.Opens} (hV : V ≤ U) :
    Function.Bijective (odTriv D hU hg hV) := by
  by_cases hVne : (V : Set X).Nonempty
  · have : Nonempty V := ⟨⟨hVne.some, hVne.some_mem⟩⟩
    have hval : ∀ a : Γ(X, V), (odTriv D hU hg hV a).1 = X.germToFunctionField V a * g := by
      intro a
      rw [odTriv_apply, odSMul_val, odRes_val_of_nonempty D hV hVne, odGerm_of_nonempty]
      rfl
    constructor
    · intro a b hab
      have := congrArg Subtype.val hab
      rw [hval, hval] at this
      exact X.germToFunctionField_injective V (mul_right_cancel₀ hg0 this)
    · intro m
      by_cases hm : m.1 = 0
      · exact ⟨0, Subtype.ext (by rw [hval]; simp [hm])⟩
      obtain ⟨a, ha⟩ := Scheme.exists_germ_eq_of_forall_zero_le_ord V (z := m.1 / g)
        (div_ne_zero hm hg0) (fun y hy hyV => by
          have hmul := Scheme.ord_mul (x := y) (div_ne_zero hm hg0) hg0
          rw [div_mul_cancel₀ _ hg0] at hmul
          have h1 := ((m.2 : ODCond D V m.1).resolve_left hm).2 ⟨y, hy⟩ hyV
          have h2 := hg ⟨y, hy⟩ (hV hyV)
          simp only at h1 h2
          omega)
      refine ⟨a, Subtype.ext ?_⟩
      rw [hval, ha]
      field_simp
  · have hVb : V = ⊥ := by
      rw [← SetLike.coe_set_eq]; simpa [Set.not_nonempty_iff_eq_empty] using hVne
    subst hVb
    have hs : Subsingleton (odGroup D ⊥) :=
      ⟨fun m n => Subtype.ext
        ((odGroup_eq_zero_of_isEmpty D (fun ⟨x⟩ => x.2.elim) m).trans
          (odGroup_eq_zero_of_isEmpty D (fun ⟨x⟩ => x.2.elim) n).symm)⟩
    exact ⟨fun a b _ => Subsingleton.elim a b, fun m => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Trivialization over `U`, on the level of sections. -/
def odTrivEquiv (hg0 : g ≠ 0) {V : X.Opens} (hV : V ≤ U) : Γ(X, V) ≃ₗ[Γ(X, V)] odGroup D V :=
  LinearEquiv.ofBijective (odTriv D hU hg hV) (odTriv_bijective D hU hg hg0 hV)

theorem odTriv_res (hg0 : g ≠ 0) {V W : X.Opens} (hV : V ≤ U) (hW : W ≤ V) (a : Γ(X, V)) :
    odTriv D hU hg (hW.trans hV) (X.presheaf.map (homOfLE hW).op a) =
      odRes D hW (odTriv D hU hg hV a) := by
  rw [odTriv_apply, odTriv_apply, odRes_smul, odRes_trans]

open SheafOfModules in
def odOverIso (hg0 : g ≠ 0) : (OD D).over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) := by
  refine ((fullyFaithfulForget _).preimageIso (PresheafOfModules.isoMk (fun V => ?_) ?_)).symm
  · exact (LinearEquiv.toModuleIso (odTrivEquiv D hU hg hg0 V.unop.hom.le))
  · intro V W f
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact odTriv_res D hU hg hg0 V.unop.hom.le (leOfHom f.unop.left) a

end KLOS

end
