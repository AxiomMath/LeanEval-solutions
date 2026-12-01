module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODIso

set_option maxSynthPendingDepth 3

/-!
# The multiplication `𝒪(E) × 𝒪(E') → 𝒪(E + E')` as a bilinear map of presheaves of modules
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

open scoped TensorProduct

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem ODCond.mul {E E' : Div X} {U : X.Opens} {x y : X.functionField} (hx : ODCond E U x)
    (hy : ODCond E' U y) : ODCond (E + E') U (x * y) := by
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  obtain ⟨hU, hx'⟩ := hx.resolve_left hx0
  obtain ⟨-, hy'⟩ := hy.resolve_left hy0
  refine Or.inr ⟨hU, fun Z hZ => ?_⟩
  have := Scheme.ord_mul (x := Z.1) hx0 hy0
  have h1 := hx' Z hZ
  have h2 := hy' Z hZ
  simp only [Pi.add_apply]
  omega

/-- The multiplication of sections. -/
def odMul (E E' : Div X) (U : X.Opens) : odGroup E U →+ odGroup E' U →+ odGroup (E + E') U :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ⟨x.1 * y.1, x.2.mul y.2⟩)
    (fun y y' => Subtype.ext (mul_add _ _ _)))
    (fun x x' => AddMonoidHom.ext fun y => Subtype.ext (add_mul _ _ _))

theorem odMul_res (E E' : Div X) {U V : X.Opens} (h : V ≤ U) (x : odGroup E U)
    (y : odGroup E' U) :
    odRes (E + E') h (odMul E E' U x y) = odMul E E' V (odRes E h x) (odRes E' h y) := by
  apply Subtype.ext
  by_cases hV : (V : Set X).Nonempty
  · rw [odRes_val_of_nonempty _ h hV]
    change x.1 * y.1 = (odRes E h x).1 * (odRes E' h y).1
    rw [odRes_val_of_nonempty _ h hV, odRes_val_of_nonempty _ h hV]
  · rw [odRes_of_empty _ h hV]
    change (0 : X.functionField) = (odRes E h x).1 * (odRes E' h y).1
    rw [odRes_of_empty _ h hV]
    simp

/-- The multiplication `𝒪(E) × 𝒪(E') → 𝒪(E + E')` as a bilinear map of presheaves of modules. -/
def odMulBilinear (E E' : Div X) :
    Stacks.BilinearMap (OD E).val (OD E').val (OD (E + E')).val where
  app U := odMul E E' U.unop
  map_smul_left U r x y := by
    apply Subtype.ext
    change (odGerm U.unop r * x.1) * y.1 = odGerm U.unop r * (x.1 * y.1)
    rw [mul_assoc]
  map_smul_right U r x y := by
    apply Subtype.ext
    change x.1 * (odGerm U.unop r * y.1) = odGerm U.unop r * (x.1 * y.1)
    rw [mul_left_comm]
  naturality {U V} f x y := by
    apply Subtype.ext
    exact congrArg Subtype.val (odMul_res E E' (leOfHom f.unop) x y)

section Bijective

variable {E E' : Div X} {U : X.Opens} (hU : (U : Set X).Nonempty) {g g' : X.functionField}
  (hg : ∀ Z : CodimOne X, Z.1 ∈ U → E Z + X.ord g Z.1 = 0)
  (hg' : ∀ Z : CodimOne X, Z.1 ∈ U → E' Z + X.ord g' Z.1 = 0)
  (hg0 : g ≠ 0) (hg0' : g' ≠ 0)

include hg hg' hg0 hg0' in
theorem odGen_prod : ∀ Z : CodimOne X, Z.1 ∈ U → (E + E') Z + X.ord (g * g') Z.1 = 0 := by
  intro Z hZ
  have := Scheme.ord_mul (x := Z.1) hg0 hg0'
  have h1 := hg Z hZ
  have h2 := hg' Z hZ
  simp only [Pi.add_apply]
  omega

theorem odTriv_val_of_nonempty {D : Div X} {g : X.functionField}
    (hg : ∀ Z : CodimOne X, Z.1 ∈ U → D Z + X.ord g Z.1 = 0) {V : X.Opens} (hV : V ≤ U)
    (hVne : (V : Set X).Nonempty) (a : Γ(X, V)) :
    haveI : Nonempty V := ⟨⟨hVne.some, hVne.some_mem⟩⟩
    (odTriv D hU hg hV a).1 = X.germToFunctionField V a * g := by
  haveI : Nonempty V := ⟨⟨hVne.some, hVne.some_mem⟩⟩
  rw [odTriv_apply, odSMul_val, odRes_val_of_nonempty D hV hVne, odGerm_of_nonempty]
  rfl

include hg hg' hg0 hg0' in
theorem odTriv_mul {V : X.Opens} (hV : V ≤ U) (a b : Γ(X, V)) :
    odMul E E' V (odTriv E hU hg hV a) (odTriv E' hU hg' hV b) =
      odTriv (E + E') hU (odGen_prod hg hg' hg0 hg0') hV (a * b) := by
  apply Subtype.ext
  by_cases hVne : (V : Set X).Nonempty
  · haveI : Nonempty V := ⟨⟨hVne.some, hVne.some_mem⟩⟩
    change (odTriv E hU hg hV a).1 * (odTriv E' hU hg' hV b).1 = _
    rw [odTriv_val_of_nonempty hU hg hV hVne, odTriv_val_of_nonempty hU hg' hV hVne,
      odTriv_val_of_nonempty hU (odGen_prod hg hg' hg0 hg0') hV hVne, map_mul]
    ring
  · have hVb : ¬ Nonempty V := fun ⟨x⟩ => hVne ⟨x.1, x.2⟩
    rw [odGroup_eq_zero_of_isEmpty _ hVb (odTriv (E + E') hU (odGen_prod hg hg' hg0 hg0') hV (a * b))]
    exact odGroup_eq_zero_of_isEmpty _ hVb (odMul E E' V _ _)

include hU hg hg' hg0 hg0' in
theorem odTensor_bijective {V : X.Opens} (hV : V ≤ U) :
    Function.Bijective (ConcreteCategory.hom (PresheafOfModules.Hom.app
      (PresheafOfModules.ofBilinear (odMulBilinear E E')) (op V))) := by
  let tA := odTrivEquiv E hU hg hg0 hV
  let tB := odTrivEquiv E' hU hg' hg0' hV
  let tC := odTrivEquiv (E + E') hU (odGen_prod hg hg' hg0 hg0') (mul_ne_zero hg0 hg0') hV
  let e : (odGroup E V ⊗[Γ(X, V)] odGroup E' V) ≃ₗ[Γ(X, V)] odGroup (E + E') V :=
    (TensorProduct.congr tA.symm tB.symm).trans ((TensorProduct.lid Γ(X, V) Γ(X, V)).trans tC)
  let f := ConcreteCategory.hom (PresheafOfModules.Hom.app
        (PresheafOfModules.ofBilinear (odMulBilinear E E')) (op V))
  have key : ∀ t, f t = e t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero f).trans (map_zero e).symm
    | add x y hx hy =>
      exact (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add e x y).symm)
    | tmul a b =>
      have h1 := PresheafOfModules.ofBilinear_tmul (odMulBilinear E E') (op V) a b
      refine h1.trans ?_
      obtain ⟨α, rfl⟩ := tA.surjective a
      obtain ⟨β, rfl⟩ := tB.surjective b
      have he : e (tA α ⊗ₜ[Γ(X, V)] tB β) = tC (α * β) := by
        simp [e]
      exact (odTriv_mul hU hg hg' hg0 hg0' hV α β).trans he.symm
  have h2 : ⇑f = ⇑e := funext key
  show Function.Bijective ⇑f
  rw [h2]
  exact e.bijective

end Bijective

end KLOS

end
