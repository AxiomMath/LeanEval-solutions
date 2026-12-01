module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3dPull
public import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.Invertible

set_option maxSynthPendingDepth 3

/-!
# Gluing the trivial line bundles along a Picard cocycle

For an open cover `V : ι → Y.Opens` and a Picard cocycle `c : PicCocycle V` (units `u i j` on
`V i ⊓ V j` satisfying the cocycle condition), we glue the trivial invertible modules on the charts
`V i` along multiplication by `u i j` and show the result is an invertible module, equipped with a
trivialization `CocycleTriv` on each chart compatible with `c`. Here `p3d_*` are the auxiliary
sections-level identifications of chart sections with functions, transition maps and their
compatibilities with restriction.

## Main results
* `KLOS.Descent.Glue.PicCocycle.glueData` : the `ModulesGlueData` of the trivial charts along `c`.
* `KLOS.Descent.Glue.PicCocycle.glued'` : the glued module.
* `KLOS.Descent.Glue.PicCocycle.gluedTriv'` : the chart trivializations `t i` of the glued module
  with `t j = c.u i j • t i` on overlaps.
* `KLOS.Descent.Glue.PicCocycle.isInvertible_glued'` : the glued module is invertible when the
  cover is a covering; re-exported as `PicCocycle.glued`, `gluedTriv`, `cls` in `GlueB4P3d`.

## References
* [Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*], Lang–Néron descent (see `BLUEPRINT-LangNeron.md`).
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Stacks.SheafOfModules

universe u
namespace KLOS.Descent.Glue
variable {Y : Scheme.{u}} {ι : Type u} {V : ι → Y.Opens}

/-- the trivial chart module -/
abbrev p3d_unitMod (V : ι → Y.Opens) (i : ι) : (V i).toScheme.Modules :=
  SheafOfModules.unit (V i).toScheme.ringCatSheaf

lemma p3d_le_range (i : ι) {U : Y.Opens} (hU : U ≤ (V i).ι.opensRange) : U ≤ V i := by
  simpa using hU

lemma p3d_range_le (i : ι) : V i ≤ (V i).ι.opensRange := by simp

/-- the ring isomorphism `Γ(Y,U) ≃ Γ(V i, ι⁻¹U)` -/
def p3d_theta (V : ι → Y.Opens) (i : ι) {U : Y.Opens} (hU : U ≤ (V i).ι.opensRange) :
    Γ(Y, U) ≃+* Γ((V i).toScheme, (V i).ι ⁻¹ᵁ U) :=
  haveI := Scheme.Hom.isIso_app (V i).ι U hU
  RingEquiv.ofBijective ((V i).ι.app U).hom (ConcreteCategory.bijective_of_isIso _)

example (i : ι) {U : Y.Opens} (hU : U ≤ (V i).ι.opensRange) (r : ToType (Y.ringCatSheaf.obj.obj (op U)))
    (x : ToType (openSections (V i).ι (p3d_unitMod V i) U)) :
    r • x = p3d_theta V i hU r * (show Γ((V i).toScheme, (V i).ι ⁻¹ᵁ U) from x) := rfl

/-- The type of sections over `U` of the rank-one module `p3d_unitMod V i` pushed forward along the open immersion `(V i).ι`. -/
abbrev p3d_Sec (V : ι → Y.Opens) (i : ι) (U : Y.Opens) : Type u :=
  ToType (openSections (V i).ι (p3d_unitMod V i) U)

lemma Sec_smul (i : ι) {U : Y.Opens} (hU : U ≤ (V i).ι.opensRange)
    (r : ToType (Y.ringCatSheaf.obj.obj (op U))) (x : p3d_Sec V i U) :
    r • x = p3d_theta V i hU r * (show Γ((V i).toScheme, (V i).ι ⁻¹ᵁ U) from x) := rfl

lemma p3d_ringEquiv_aux {A B : Type*} [CommRing A] [CommRing B] (θ : A ≃+* B) (r : A) (x : B) :
    θ.symm (θ r * x) = r * θ.symm x := by
  rw [map_mul, RingEquiv.symm_apply_apply]

/-- chart sections are the functions -/
def p3d_secEquiv (V : ι → Y.Opens) (i : ι) {U : Y.Opens} (hU : U ≤ (V i).ι.opensRange) :
    openSections (V i).ι (p3d_unitMod V i) U ≃ₗ[ToType (Y.ringCatSheaf.obj.obj (op U))]
      ToType (Y.ringCatSheaf.obj.obj (op U)) where
  toFun x := (p3d_theta V i hU).symm (show Γ((V i).toScheme, (V i).ι ⁻¹ᵁ U) from x)
  invFun a := (show Γ((V i).toScheme, (V i).ι ⁻¹ᵁ U) from p3d_theta V i hU a)
  map_add' x y := map_add (p3d_theta V i hU).symm
    (show Γ((V i).toScheme, (V i).ι ⁻¹ᵁ U) from x) (show Γ((V i).toScheme, (V i).ι ⁻¹ᵁ U) from y)
  map_smul' r x := p3d_ringEquiv_aux (p3d_theta V i hU) r (show Γ((V i).toScheme, (V i).ι ⁻¹ᵁ U) from x)
  left_inv x := (p3d_theta V i hU).apply_symm_apply _
  right_inv a := (p3d_theta V i hU).symm_apply_apply _

/-- multiplication by a unit -/
def p3d_mulUnit {U : Y.Opens} (a : (Γ(Y, U))ˣ) :
    ToType (Y.ringCatSheaf.obj.obj (op U)) ≃ₗ[ToType (Y.ringCatSheaf.obj.obj (op U))]
      ToType (Y.ringCatSheaf.obj.obj (op U)) where
  toFun x := (a : Γ(Y, U)) * (show Γ(Y, U) from x)
  invFun x := ((a⁻¹ : (Γ(Y, U))ˣ) : Γ(Y, U)) * (show Γ(Y, U) from x)
  map_add' x y := mul_add (a : Γ(Y, U)) (show Γ(Y, U) from x) (show Γ(Y, U) from y)
  map_smul' r x := mul_left_comm (a : Γ(Y, U)) (show Γ(Y, U) from r) (show Γ(Y, U) from x)
  left_inv x := by
    show ((a⁻¹ : (Γ(Y, U))ˣ) : Γ(Y, U)) * ((a : Γ(Y, U)) * (show Γ(Y, U) from x)) = _
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by
    show (a : Γ(Y, U)) * (((a⁻¹ : (Γ(Y, U))ˣ) : Γ(Y, U)) * (show Γ(Y, U) from x)) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]

/-- the transition: multiplication by `u i j` -/
def p3d_transEquiv (c : PicCocycle V) (i j : ι) {U : Y.Opens} (hi : U ≤ (V i).ι.opensRange)
    (hj : U ≤ (V j).ι.opensRange) :
    openSections (V i).ι (p3d_unitMod V i) U ≃ₗ[ToType (Y.ringCatSheaf.obj.obj (op U))]
      openSections (V j).ι (p3d_unitMod V j) U :=
  ((p3d_secEquiv V i hi).trans (p3d_mulUnit
      (Units.map (CocycleTriv.rf Y (le_inf (p3d_le_range i hi) (p3d_le_range j hj)) : _ →* _)
      (c.u i j)))).trans (p3d_secEquiv V j hj).symm

lemma p3d_theta_rf (i : ι) {U W : Y.Opens} (hU : U ≤ (V i).ι.opensRange) (hWU : W ≤ U)
    (r : Γ(Y, U)) :
    p3d_theta V i (hWU.trans hU) (CocycleTriv.rf Y hWU r) =
      (V i).toScheme.presheaf.map ((Opens.map (V i).ι.base).map (homOfLE hWU)).op (p3d_theta V i hU r) := by
  have := (V i).ι.naturality (homOfLE hWU).op
  exact congr($this r)

lemma p3d_secEquiv_map (i : ι) {U W : Y.Opens} (hU : U ≤ (V i).ι.opensRange) (hWU : W ≤ U)
    (s : openSections (V i).ι (p3d_unitMod V i) U) :
    p3d_secEquiv V i (hWU.trans hU)
      (((Scheme.Modules.pushforward (V i).ι).obj (p3d_unitMod V i)).val.map (homOfLE hWU).op s) =
    CocycleTriv.rf Y hWU (p3d_secEquiv V i hU s) := by
  apply (p3d_theta V i (hWU.trans hU)).injective
  show p3d_theta V i (hWU.trans hU) ((p3d_theta V i (hWU.trans hU)).symm
      (show Γ((V i).toScheme, (V i).ι ⁻¹ᵁ W) from
        (((Scheme.Modules.pushforward (V i).ι).obj (p3d_unitMod V i)).val.map (homOfLE hWU).op s))) =
    p3d_theta V i (hWU.trans hU) (CocycleTriv.rf Y hWU ((p3d_theta V i hU).symm
      (show Γ((V i).toScheme, (V i).ι ⁻¹ᵁ U) from s)))
  rw [p3d_theta_rf i hU hWU, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rfl

/-- the unit `u i j` restricted to `U` -/
abbrev p3d_uU (c : PicCocycle V) (i j : ι) {U : Y.Opens} (hi : U ≤ (V i).ι.opensRange)
    (hj : U ≤ (V j).ι.opensRange) : Γ(Y, U) :=
  CocycleTriv.rf Y (le_inf (p3d_le_range i hi) (p3d_le_range j hj)) (c.u i j : Γ(Y, V i ⊓ V j))

/-- The comparison map from sections of the unit module on the chart `V i` over `U ≤ range (V i).ι` to `Γ(Y, U)`, as a function (abbreviation for `p3d_secEquiv`). -/
abbrev p3d_secG (V : ι → Y.Opens) (i : ι) {U : Y.Opens} (hU : U ≤ (V i).ι.opensRange)
    (x : openSections (V i).ι (p3d_unitMod V i) U) : Γ(Y, U) := p3d_secEquiv V i hU x

lemma p3d_secEquiv_transEquiv (c : PicCocycle V) (i j : ι) {U : Y.Opens} (hi : U ≤ (V i).ι.opensRange)
    (hj : U ≤ (V j).ι.opensRange) (x : openSections (V i).ι (p3d_unitMod V i) U) :
    p3d_secEquiv V j hj (p3d_transEquiv c i j hi hj x) =
      (show ToType (Y.ringCatSheaf.obj.obj (op U)) from
        (p3d_uU c i j hi hj : Γ(Y, U)) * (show Γ(Y, U) from p3d_secEquiv V i hi x)) :=
  (p3d_secEquiv V j hj).apply_symm_apply _

lemma p3d_rf_rf {U W Z : Y.Opens} (h : W ≤ U) (h' : Z ≤ W) (x : Γ(Y, U)) :
    CocycleTriv.rf Y h' (CocycleTriv.rf Y h x) = CocycleTriv.rf Y (h'.trans h) x := by
  simp only [CocycleTriv.rf, ← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]; rfl

lemma p3d_uU_rf (c : PicCocycle V) (i j : ι) {U W : Y.Opens} (hi : U ≤ (V i).ι.opensRange)
    (hj : U ≤ (V j).ι.opensRange) (hWU : W ≤ U) :
    CocycleTriv.rf Y hWU (p3d_uU c i j hi hj) = p3d_uU c i j (hWU.trans hi) (hWU.trans hj) := by
  simp only [p3d_uU, p3d_rf_rf]

lemma p3d_transEquiv_map (c : PicCocycle V) (i j : ι) {U W : Y.Opens} (hi : U ≤ (V i).ι.opensRange)
    (hj : U ≤ (V j).ι.opensRange) (hWU : W ≤ U) (x : openSections (V i).ι (p3d_unitMod V i) U) :
    p3d_transEquiv c i j (hWU.trans hi) (hWU.trans hj)
      (((Scheme.Modules.pushforward (V i).ι).obj (p3d_unitMod V i)).val.map (homOfLE hWU).op x) =
    ((Scheme.Modules.pushforward (V j).ι).obj (p3d_unitMod V j)).val.map (homOfLE hWU).op
      (p3d_transEquiv c i j hi hj x) := by
  apply (p3d_secEquiv V j (hWU.trans hj)).injective
  refine (p3d_secEquiv_transEquiv c i j _ _ _).trans (Eq.trans ?_ (p3d_secEquiv_map j hj hWU _).symm)
  rw [p3d_secEquiv_transEquiv c i j hi hj x]
  have m1 := p3d_secEquiv_map i hi hWU x
  have u1 := p3d_uU_rf c i j hi hj hWU
  show p3d_uU c i j (hWU.trans hi) (hWU.trans hj) * p3d_secG V i (hWU.trans hi) _ = CocycleTriv.rf Y hWU
    (p3d_uU c i j hi hj * p3d_secG V i hi x)
  rw [map_mul, u1]
  exact congrArg _ m1

lemma p3d_uU_cocycle (c : PicCocycle V) (i j l : ι) {U : Y.Opens} (hi : U ≤ (V i).ι.opensRange)
    (hj : U ≤ (V j).ι.opensRange) (hl : U ≤ (V l).ι.opensRange) :
    p3d_uU c i j hi hj * p3d_uU c j l hj hl = p3d_uU c i l hi hl := by
  have hU : U ≤ V i ⊓ V j ⊓ V l := le_inf (le_inf (p3d_le_range i hi) (p3d_le_range j hj)) (p3d_le_range l hl)
  have h := congrArg (CocycleTriv.rf Y hU) (c.cocycle i j l)
  rw [map_mul] at h
  simp only [p3d_uU]
  convert h using 2 <;> simp only [p3d_rf_rf] <;> rfl

lemma p3d_transEquiv_trans (c : PicCocycle V) (i j l : ι) {U : Y.Opens} (hi : U ≤ (V i).ι.opensRange)
    (hj : U ≤ (V j).ι.opensRange) (hl : U ≤ (V l).ι.opensRange)
    (x : openSections (V i).ι (p3d_unitMod V i) U) :
    p3d_transEquiv c j l hj hl (p3d_transEquiv c i j hi hj x) = p3d_transEquiv c i l hi hl x := by
  apply (p3d_secEquiv V l hl).injective
  refine (p3d_secEquiv_transEquiv c j l hj hl _).trans (Eq.trans ?_ (p3d_secEquiv_transEquiv c i l hi hl x).symm)
  show p3d_uU c j l hj hl * p3d_secG V j hj (p3d_transEquiv c i j hi hj x) = p3d_uU c i l hi hl * p3d_secG V i hi x
  have e : p3d_secG V j hj (p3d_transEquiv c i j hi hj x) = p3d_uU c i j hi hj * p3d_secG V i hi x :=
    p3d_secEquiv_transEquiv c i j hi hj x
  rw [e, ← mul_assoc, mul_comm (p3d_uU c j l hj hl) (p3d_uU c i j hi hj), p3d_uU_cocycle c i j l hi hj hl]

/-- the glueing datum of the trivial charts along `c` -/
def PicCocycle.glueData (c : PicCocycle V) :
    ModulesGlueData Y (fun i => (V i).ι) where
  mod := p3d_unitMod V
  trans i j _ hi hj := p3d_transEquiv c i j hi hj
  trans_map i j _ _ hi hj hWV s := p3d_transEquiv_map c i j hi hj hWV s
  trans_trans i j l _ hi hj hl s := p3d_transEquiv_trans c i j l hi hj hl s

/-- the glued module -/
abbrev PicCocycle.glued' (c : PicCocycle V) : Y.Modules := c.glueData.glued

/-- coordinates on the glued module -/
def p3d_Phi (c : PicCocycle V) (i : ι) {U : Y.Opens} (hU : U ≤ (V i).ι.opensRange) :
    c.glueData.glued.val.obj (op U) ≃ₗ[ToType (Y.ringCatSheaf.obj.obj (op U))]
      ToType (Y.ringCatSheaf.obj.obj (op U)) :=
  ((c.glueData.chartSectionsIso i hU).toLinearEquiv).trans (p3d_secEquiv V i hU)

/-- The comparison map `Γ(glued, U) → Γ(Y, U)` over `U ≤ range (V i).ι` induced by `p3d_Phi`, as a function. -/
abbrev p3d_PhiG (c : PicCocycle V) (i : ι) {U : Y.Opens} (hU : U ≤ (V i).ι.opensRange)
    (x : Γ(c.glueData.glued, U)) : Γ(Y, U) := p3d_Phi c i hU x

lemma p3d_Phi_rs (c : PicCocycle V) (i : ι) {U W : Y.Opens} (hU : U ≤ (V i).ι.opensRange)
    (hWU : W ≤ U) (x : Γ(c.glueData.glued, U)) :
    p3d_Phi c i (hWU.trans hU) (c.glueData.glued.presheaf.map (homOfLE hWU).op x) =
      CocycleTriv.rf Y hWU (p3d_Phi c i hU x) := by
  have h := c.glueData.chartSectionsIso_restrict i hU hWU x
  have h2 := p3d_secEquiv_map i hU hWU ((c.glueData.chartSectionsIso i hU).hom x)
  exact (congrArg (p3d_secEquiv V i (hWU.trans hU)) h).trans h2

lemma p3d_Phi_trans (c : PicCocycle V) (i j : ι) {U : Y.Opens} (hi : U ≤ (V i).ι.opensRange)
    (hj : U ≤ (V j).ι.opensRange) (x : Γ(c.glueData.glued, U)) :
    p3d_PhiG c j hj x = p3d_uU c i j hi hj * p3d_PhiG c i hi x := by
  have h := c.glueData.trans_chartSectionsIso i j hi hj x
  exact (congrArg (p3d_secEquiv V j hj) h.symm).trans (p3d_secEquiv_transEquiv c i j hi hj _)

lemma p3d_Phi_t (c : PicCocycle V) (i : ι) {U : Y.Opens} (hU : U ≤ V i) :
    p3d_PhiG c i (hU.trans (p3d_range_le i))
      (c.glueData.glued.presheaf.map (homOfLE hU).op ((p3d_Phi c i (p3d_range_le i)).symm 1)) = 1 := by
  have : p3d_PhiG c i (p3d_range_le i) ((p3d_Phi c i (p3d_range_le i)).symm 1) = 1 := (p3d_Phi c i _).apply_symm_apply 1
  exact (p3d_Phi_rs c i (p3d_range_le i) hU _).trans ((congrArg (CocycleTriv.rf Y hU) this).trans (map_one _))

/-- The canonical trivialisation of the line bundle glued from a Picard cocycle `c`: on chart `i` it is the preimage of `1` under `p3d_Phi`. -/
def PicCocycle.gluedTriv' (c : PicCocycle V) : CocycleTriv c c.glueData.glued where
  t i := (p3d_Phi c i (p3d_range_le i)).symm 1
  free i U hU := by
    have key : ∀ r : Γ(Y, U), p3d_Phi c i (hU.trans (p3d_range_le i))
        (r • c.glueData.glued.presheaf.map (homOfLE hU).op ((p3d_Phi c i (p3d_range_le i)).symm 1)) =
        r := by
      intro r
      have h1 := (p3d_Phi c i (hU.trans (p3d_range_le i))).map_smul r
        (c.glueData.glued.presheaf.map (homOfLE hU).op ((p3d_Phi c i (p3d_range_le i)).symm 1))
      refine h1.trans ?_
      have h2 := p3d_Phi_t c i hU
      change r * p3d_PhiG c i (hU.trans (p3d_range_le i)) _ = r
      rw [h2, mul_one]
    have hf : (fun r : Γ(Y, U) => r • c.glueData.glued.presheaf.map (homOfLE hU).op
        ((p3d_Phi c i (p3d_range_le i)).symm 1)) = fun r => (p3d_Phi c i (hU.trans (p3d_range_le i))).symm r := by
      funext r
      apply (p3d_Phi c i (hU.trans (p3d_range_le i))).injective
      exact (key r).trans ((p3d_Phi c i (hU.trans (p3d_range_le i))).apply_symm_apply r).symm
    show Function.Bijective (fun r : Γ(Y, U) => r • c.glueData.glued.presheaf.map (homOfLE hU).op
        ((p3d_Phi c i (p3d_range_le i)).symm 1))
    rw [hf]
    exact (p3d_Phi c i (hU.trans (p3d_range_le i))).symm.bijective
  rel i j := by
    have hi : V i ⊓ V j ≤ (V i).ι.opensRange := inf_le_left.trans (p3d_range_le i)
    have hj : V i ⊓ V j ≤ (V j).ι.opensRange := inf_le_right.trans (p3d_range_le j)
    apply (p3d_Phi c j hj).injective
    have e1 : p3d_PhiG c j hj (c.glueData.glued.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op
        ((p3d_Phi c i (p3d_range_le i)).symm 1)) = p3d_uU c i j hi hj := by
      exact (p3d_Phi_trans c i j hi hj _).trans
        ((congrArg (fun z => p3d_uU c i j hi hj * z) (p3d_Phi_t c i (inf_le_left : V i ⊓ V j ≤ V i))).trans
          (mul_one _))
    have e2 : p3d_uU c i j hi hj = (c.u i j : Γ(Y, V i ⊓ V j)) :=
      CocycleTriv.rf_refl' Y (U := V i ⊓ V j) le_rfl _
    have e3 := (p3d_Phi c j hj).map_smul (c.u i j : Γ(Y, V i ⊓ V j))
      (c.glueData.glued.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op
        ((p3d_Phi c j (p3d_range_le j)).symm 1))
    have e4 := p3d_Phi_t c j (inf_le_right : V i ⊓ V j ≤ V j)
    refine e1.trans (e2.trans ?_)
    refine Eq.trans ?_ e3.symm
    change _ = (c.u i j : Γ(Y, V i ⊓ V j)) * p3d_PhiG c j (inf_le_right.trans (p3d_range_le j)) _
    exact (mul_one _).symm.trans (congrArg _ e4.symm)

theorem PicCocycle.isInvertible_glued' (c : PicCocycle V) (hV : (⨆ i, V i) = ⊤) :
    Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf c.glueData.glued := by
  have hf : ⨆ i, ((fun i => (V i).ι) i).opensRange = ⊤ := by
    simpa using hV
  have h : Stacks.Ample.IsInvertibleModule Y c.glueData.glued :=
    c.glueData.isInvertibleModule_glued hf fun i => Stacks.Ample.isInvertibleModule_unit (V i).toScheme
  exact Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ h


end KLOS.Descent.Glue

end
