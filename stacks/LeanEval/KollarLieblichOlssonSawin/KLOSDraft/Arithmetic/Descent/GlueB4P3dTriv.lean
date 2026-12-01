module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3
public import StacksFrontier.Topology.Sheaves.Basis.ModuleHomOnBasis
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, P3d: modules trivialised along a cocycle, and their universal property
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS.Descent.Glue

variable {Y : Scheme.{u}} {ι : Type u} {V : ι → Y.Opens}

/-- A module `N` with sections `t i` over `V i` that freely generate it there and satisfy
`t i = u i j • t j` on overlaps. -/
structure CocycleTriv (c : PicCocycle V) (N : Y.Modules) where
  t : ∀ i, Γ(N, V i)
  free : ∀ i (U : Y.Opens) (hU : U ≤ V i),
    Function.Bijective (fun r : Γ(Y, U) => r • N.presheaf.map (homOfLE hU).op (t i))
  rel : ∀ i j, N.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (t i) =
    (c.u i j : Γ(Y, V i ⊓ V j)) • N.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (t j)

namespace CocycleTriv

variable {c : PicCocycle V} {N H : Y.Modules} (T : CocycleTriv c N)

/-- the coordinate of a section over `U ≤ V i` with respect to `t i` -/
def coord (i : ι) {U : Y.Opens} (hU : U ≤ V i) : Γ(N, U) ≃ Γ(Y, U) :=
  (Equiv.ofBijective _ (T.free i U hU)).symm

/-- restriction of sections of `N` -/
abbrev rs (N : Y.Modules) {U W : Y.Opens} (h : U ≤ W) : Γ(N, W) → Γ(N, U) :=
  N.presheaf.map (homOfLE h).op

/-- restriction of functions -/
abbrev rf (Y : Scheme.{u}) {U W : Y.Opens} (h : U ≤ W) : Γ(Y, W) →+* Γ(Y, U) :=
  (Y.presheaf.map (homOfLE h).op).hom

/-- the linear equivalence `Γ(Y,U) ≃ Γ(N,U)`, `r ↦ r • t i` -/
def triv (i : ι) {U : Y.Opens} (hU : U ≤ V i) : Γ(Y, U) ≃ₗ[Γ(Y, U)] Γ(N, U) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(Y, U) Γ(N, U) (rs N hU (T.t i)))
    (T.free i U hU)

lemma triv_apply (i : ι) {U : Y.Opens} (hU : U ≤ V i) (r : Γ(Y, U)) :
    T.triv i hU r = r • rs N hU (T.t i) := rfl

lemma rs_smul (N : Y.Modules) {U W : Y.Opens} (h : U ≤ W) (r : Γ(Y, W)) (x : Γ(N, W)) :
    rs N h (r • x) = rf Y h r • rs N h x :=
  Scheme.Modules.map_smul N (homOfLE h) r x

lemma rs_rs (N : Y.Modules) {U W Z : Y.Opens} (h : U ≤ W) (h' : W ≤ Z) (x : Γ(N, Z)) :
    rs N h (rs N h' x) = rs N (h.trans h') x := by
  simp only [rs, ← ConcreteCategory.comp_apply, ← N.presheaf.map_comp]; rfl

lemma rs_refl (N : Y.Modules) {U : Y.Opens} (h : U ≤ U) (x : Γ(N, U)) : rs N h x = x := by
  have : (homOfLE h).op = 𝟙 (op U) := rfl
  simp only [rs, this, N.presheaf.map_id]; rfl

lemma app_rs {N H : Y.Modules} (φ : N ⟶ H) {U W : Y.Opens} (h : U ≤ W) (x : Γ(N, W)) :
    φ.app U (rs N h x) = rs H h (φ.app W x) := by
  have := φ.mapPresheaf.naturality (homOfLE h).op
  exact congr($this x)

/-- coordinates restrict -/
lemma triv_symm_rs (i : ι) {U U' : Y.Opens} (hU : U ≤ V i) (hU' : U' ≤ U) (n : Γ(N, U)) :
    (T.triv i (hU'.trans hU)).symm (rs N hU' n) = rf Y hU' ((T.triv i hU).symm n) := by
  apply (T.triv i (hU'.trans hU)).injective
  rw [LinearEquiv.apply_symm_apply, triv_apply]
  conv_lhs => rw [← (T.triv i hU).apply_symm_apply n, triv_apply]
  rw [rs_smul, rs_rs]

/-- change of chart -/
lemma triv_symm_trans (i j : ι) {U : Y.Opens} (hi : U ≤ V i) (hj : U ≤ V j) (n : Γ(N, U)) :
    (T.triv j hj).symm n = (T.triv i hi).symm n *
      rf Y (le_inf hi hj) (c.u i j : Γ(Y, V i ⊓ V j)) := by
  apply (T.triv j hj).injective
  rw [LinearEquiv.apply_symm_apply, triv_apply, mul_smul]
  have h1 := congrArg (rs N (le_inf hi hj)) (T.rel i j)
  rw [rs_rs, rs_smul, rs_rs] at h1
  conv_lhs => rw [← (T.triv i hi).apply_symm_apply n, triv_apply]
  exact congrArg (fun x => (T.triv i hi).symm n • x) h1

/-- the basis of opens lying in some `V i` -/
abbrev basisIdx (V : ι → Y.Opens) := Σ i : ι, {U : Y.Opens // U ≤ V i}

lemma isBasis_basis (hV : (⨆ i, V i) = ⊤) :
    Opens.IsBasis (Set.range fun a : basisIdx V => a.2.1) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  have hx' : x ∈ ⨆ i, V i := hV ▸ Opens.mem_top x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
  exact ⟨W ⊓ V i, ⟨⟨i, W ⊓ V i, inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩

/-- uniqueness half of the universal property -/
theorem hom_ext (hV : (⨆ i, V i) = ⊤) {χ χ' : N ⟶ H}
    (h : ∀ i, χ.app (V i) (T.t i) = χ'.app (V i) (T.t i)) : χ = χ' := by
  refine Stacks.BasisRestriction.moduleSheafHom_ext_onBasis N H (fun a : basisIdx V => a.2.1)
    (isBasis_basis hV) χ χ' fun ⟨i, U, hU⟩ => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun n => ?_)
  obtain ⟨r, rfl⟩ := (T.triv i hU).surjective n
  change χ.app U _ = χ'.app U _
  rw [triv_apply, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
  congr 1
  exact (app_rs χ hU (T.t i)).trans ((congrArg _ (h i)).trans (app_rs χ' hU (T.t i)).symm)

/-- the local map `Γ(N,U) → Γ(H,U)`, `r • t i ↦ r • h i` -/
def locMap (h : ∀ i, Γ(H, V i)) (i : ι) {U : Y.Opens} (hU : U ≤ V i) :
    Γ(N, U) →ₗ[Γ(Y, U)] Γ(H, U) :=
  (LinearMap.toSpanSingleton Γ(Y, U) Γ(H, U) (rs H hU (h i))) ∘ₗ (T.triv i hU).symm.toLinearMap

lemma locMap_apply (h : ∀ i, Γ(H, V i)) (i : ι) {U : Y.Opens} (hU : U ≤ V i) (n : Γ(N, U)) :
    T.locMap h i hU n = (T.triv i hU).symm n • rs H hU (h i) := rfl

lemma locMap_compat (h : ∀ i, Γ(H, V i))
    (hrel : ∀ i j, rs H (inf_le_left : V i ⊓ V j ≤ V i) (h i) =
      (c.u i j : Γ(Y, V i ⊓ V j)) • rs H (inf_le_right : V i ⊓ V j ≤ V j) (h j))
    (i j : ι) {U U' : Y.Opens} (hU : U ≤ V i) (hU' : U' ≤ V j) (hb : U' ≤ U) (s : Γ(N, U)) :
    T.locMap h j hU' (rs N hb s) = rs H hb (T.locMap h i hU s) := by
  have hi' : U' ≤ V i := hb.trans hU
  have h1 := T.triv_symm_trans i j hi' hU' (rs N hb s)
  rw [T.triv_symm_rs i hU hb] at h1
  have h2 := congrArg (rs H (le_inf hi' hU')) (hrel i j)
  rw [rs_rs, rs_smul, rs_rs] at h2
  rw [locMap_apply, locMap_apply, h1, mul_smul, rs_smul, rs_rs]
  congr 1
  exact h2.symm

/-- existence half of the universal property -/
theorem exists_hom (hV : (⨆ i, V i) = ⊤) (h : ∀ i, Γ(H, V i))
    (hrel : ∀ i j, rs H (inf_le_left : V i ⊓ V j ≤ V i) (h i) =
      (c.u i j : Γ(Y, V i ⊓ V j)) • rs H (inf_le_right : V i ⊓ V j ≤ V j) (h j)) :
    ∃ χ : N ⟶ H, ∀ i, χ.app (V i) (T.t i) = h i := by
  have hcomp : Stacks.BasisRestriction.IsCompatibleOnBasis N H (fun a : basisIdx V => a.2.1)
      (fun ⟨i, U, hU⟩ => ModuleCat.ofHom (T.locMap h i hU)) := by
    rintro ⟨i, U, hU⟩ ⟨j, U', hU'⟩ (hb : U' ≤ U) s
    exact T.locMap_compat h hrel i j hU hU' hb s
  refine ⟨Stacks.BasisRestriction.moduleSheafHomOfSectionHomOnBasis N H _ _ (isBasis_basis hV) hcomp, fun i => ?_⟩
  have := congrArg (fun f => f (T.t i))
    (Stacks.BasisRestriction.moduleSheafHomOfSectionHomOnBasis_app N H (fun a : basisIdx V => a.2.1) _
      (isBasis_basis hV) hcomp ⟨i, V i, le_rfl⟩)
  refine this.trans ?_
  change T.locMap h i le_rfl (T.t i) = h i
  have h1 : (T.triv i (le_refl (V i))).symm (T.t i) = 1 := by
    rw [LinearEquiv.symm_apply_eq, triv_apply, one_smul, rs_refl]
  rw [locMap_apply, h1, one_smul, rs_refl]

/-- two modules trivialised along the same cocycle are isomorphic -/
def iso {N₁ N₂ : Y.Modules} (T₁ : CocycleTriv c N₁) (T₂ : CocycleTriv c N₂)
    (hV : (⨆ i, V i) = ⊤) : N₁ ≅ N₂ :=
  have e12 := T₁.exists_hom hV T₂.t T₂.rel
  have e21 := T₂.exists_hom hV T₁.t T₁.rel
  { hom := e12.choose
    inv := e21.choose
    hom_inv_id := T₁.hom_ext hV fun i => by
      change e21.choose.app _ (e12.choose.app _ _) = _
      rw [e12.choose_spec, e21.choose_spec]; rfl
    inv_hom_id := T₂.hom_ext hV fun i => by
      change e12.choose.app _ (e21.choose.app _ _) = _
      rw [e21.choose_spec, e12.choose_spec]; rfl }

end CocycleTriv

end KLOS.Descent.Glue

end
