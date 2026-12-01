module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.GysinCartierIntersection
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSectionsCotangent

set_option maxSynthPendingDepth 3

/-!
# Local coordinates of sections of an invertible module at a point

For an invertible module `L` on `Y` and a point `y`, a *frame* around `y` is an affine open `U ∋ y`
with `L|_U ≅ 𝒪_U`. It gives coordinates `ψ_V : Γ(L, V) → Γ(Y, V)` for all `V ≤ U`, natural in `V`,
hence a stalk coordinate `κ : L_y → 𝒪_{Y,y}` and the formula `stalk Z(s) y = (κ s_y)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS.Bertini.S16

variable {Y : Scheme.{u}} (L : Y.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]

/-- A trivialising affine open around `y`. -/
structure Frame (y : Y) where
  U : Y.affineOpens
  e : L.over U.1 ≅ SheafOfModules.unit (Y.ringCatSheaf.over U.1)
  hy : y ∈ U.1

theorem exists_frame (y : Y) : Nonempty (Frame L y) := by
  obtain ⟨U, eU, -, hyU, -⟩ := Stacks.Chow.exists_affine_frame_subset Y L y ⊤ trivial
  exact ⟨⟨U, eU, hyU⟩⟩

variable {L}

/-- The coordinate `Γ(L, V) → Γ(Y, V)` for `V ≤ U`. -/
def Frame.ψ {y : Y} (F : Frame L y) (V : Y.Opens) (hV : V ≤ F.U.1) :
    Γ(L, V) →ₗ[Γ(Y, V)] Γ(Y, V) :=
  (F.e.hom.val.app (op (Over.mk (homOfLE hV)))).hom

theorem Frame.ψ_nat {y : Y} (F : Frame L y) (V W : Y.Opens) (hV : V ≤ F.U.1) (hWV : W ≤ V)
    (m : Γ(L, V)) :
    F.ψ W (hWV.trans hV) (L.presheaf.map (homOfLE hWV).op m) =
      Y.presheaf.map (homOfLE hWV).op (F.ψ V hV m) :=
  PresheafOfModules.naturality_apply F.e.hom.val
    (Over.homMk (homOfLE hWV) : Over.mk (homOfLE (hWV.trans hV)) ⟶ Over.mk (homOfLE hV)).op m

theorem Frame.ψ_bijective {y : Y} (F : Frame L y) (V : Y.Opens) (hV : V ≤ F.U.1) :
    Function.Bijective (F.ψ V hV) :=
  ⟨Function.LeftInverse.injective
      (g := (F.e.inv.val.app (op (Over.mk (homOfLE hV)))).hom)
      fun m => Stacks.SheafOfModules.inv_val_app_hom_val_app F.e
        (op (Over.mk (homOfLE hV))) m,
    fun z => ⟨_, Stacks.SheafOfModules.hom_val_app_inv_val_app F.e
      (op (Over.mk (homOfLE hV))) z⟩⟩

/-- The stalk coordinate of a global section. -/
def Frame.coord {y : Y} (F : Frame L y) (s : Γ(L, ⊤)) : Y.presheaf.stalk y :=
  Y.presheaf.germ F.U.1 y F.hy
    (F.ψ F.U.1 le_rfl (L.presheaf.map (homOfLE (le_top : F.U.1 ≤ ⊤)).op s))

theorem Frame.stalk_zeroScheme {y : Y} (F : Frame L y) (s : Γ(L, ⊤)) :
    IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection Y L s) y =
      Ideal.span {F.coord s} := by
  rw [IdealSheafData.stalk_eq_map_germ _ y F.U F.hy,
    Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme,
    Stacks.Divisors.zeroScheme_ideal_of_trivialization Y L s F.U
      (LinearEquiv.ofBijective (F.ψ F.U.1 le_rfl) (F.ψ_bijective _ le_rfl)) _ rfl,
    Ideal.map_span, Set.image_singleton]
  rfl

open scoped Stacks.ModuleStalk

/-- The coordinate is compatible with germs: two sections with the same germ have the same
germ of coordinates. -/
theorem Frame.germ_ψ_congr {y : Y} (F : Frame L y) {V V' : Y.Opens} (hV : V ≤ F.U.1)
    (hV' : V' ≤ F.U.1) (hyV : y ∈ V) (hyV' : y ∈ V') (m : Γ(L, V)) (m' : Γ(L, V'))
    (h : (L.presheaf.germ V y hyV).hom m = (L.presheaf.germ V' y hyV').hom m') :
    Y.presheaf.germ V y hyV (F.ψ V hV m) = Y.presheaf.germ V' y hyV' (F.ψ V' hV' m') := by
  obtain ⟨W, hyW, iV, iV', hW⟩ := TopCat.Presheaf.germ_eq L.presheaf y hyV hyV' m m' h
  have h1 := F.ψ_nat V W hV (leOfHom iV) m
  have h2 := F.ψ_nat V' W hV' (leOfHom iV') m'
  have h3 : F.ψ W ((leOfHom iV).trans hV) (L.presheaf.map (homOfLE (leOfHom iV)).op m) =
      F.ψ W ((leOfHom iV').trans hV') (L.presheaf.map (homOfLE (leOfHom iV')).op m') := by
    have : L.presheaf.map (homOfLE (leOfHom iV)).op m = L.presheaf.map (homOfLE (leOfHom iV')).op m' := hW
    exact congrArg (F.ψ W ((leOfHom iV).trans hV)) this
  have e1 := TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (leOfHom iV)) y hyW (F.ψ V hV m)
  have e2 := TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (leOfHom iV')) y hyW (F.ψ V' hV' m')
  rw [← e1, ← e2, ← h1, ← h2, h3]

theorem Frame.coord_zero {y : Y} (F : Frame L y) : F.coord 0 = 0 := by
  simp [Frame.coord]

theorem Frame.coord_add {y : Y} (F : Frame L y) (s t : Γ(L, ⊤)) :
    F.coord (s + t) = F.coord s + F.coord t := by
  simp [Frame.coord]

theorem Frame.coord_smul {y : Y} (F : Frame L y) (r : Γ(Y, ⊤)) (s : Γ(L, ⊤)) :
    F.coord (r • s) = Y.presheaf.germ ⊤ y (TopologicalSpace.Opens.mem_top y) r * F.coord s := by
  have h1 : L.presheaf.map (homOfLE (le_top : F.U.1 ≤ ⊤)).op (r • s) =
      (Y.presheaf.map (homOfLE (le_top : F.U.1 ≤ ⊤)).op r) •
        L.presheaf.map (homOfLE (le_top : F.U.1 ≤ ⊤)).op s :=
    PresheafOfModules.map_smul _ _ _ _
  unfold Frame.coord
  rw [h1, LinearMap.map_smul, smul_eq_mul, map_mul]
  congr 1
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

/-- The stalk coordinate `κ : L_y → 𝒪_{Y,y}`. -/
theorem Frame.exists_kappa {y : Y} (F : Frame L y) :
    ∃ κ : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf y →ₗ[Y.presheaf.stalk y]
        Y.presheaf.stalk y,
      ∀ (V : Y.Opens) (hV : V ≤ F.U.1) (hyV : y ∈ V) (m : Γ(L, V)),
        κ ((L.presheaf.germ V y hyV).hom m) = Y.presheaf.germ V y hyV (F.ψ V hV m) := by
  classical
  have hrep : ∀ z : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf y,
      ∃ (V : Y.Opens) (hV : V ≤ F.U.1) (hyV : y ∈ V) (m : Γ(L, V)),
        (L.presheaf.germ V y hyV).hom m = z := fun z => by
    obtain ⟨V, hV, hyV, m, hm⟩ := TopCat.Presheaf.exists_le_germ_eq L.presheaf z F.hy
    exact ⟨V, hV, hyV, m, hm⟩
  let κ0 : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf y → Y.presheaf.stalk y := fun z =>
    Y.presheaf.germ (hrep z).choose y (hrep z).choose_spec.choose_spec.choose
      (F.ψ _ (hrep z).choose_spec.choose (hrep z).choose_spec.choose_spec.choose_spec.choose)
  have hκ0 : ∀ (V : Y.Opens) (hV : V ≤ F.U.1) (hyV : y ∈ V) (m : Γ(L, V)),
      κ0 ((L.presheaf.germ V y hyV).hom m) = Y.presheaf.germ V y hyV (F.ψ V hV m) := by
    intro V hV hyV m
    exact F.germ_ψ_congr _ hV _ hyV _ _
      (hrep ((L.presheaf.germ V y hyV).hom m)).choose_spec.choose_spec.choose_spec.choose_spec
  -- restriction of a representative to a smaller open
  have hres : ∀ (V W : Y.Opens) (hW : W ≤ V) (hyW : y ∈ W) (hyV : y ∈ V) (m : Γ(L, V)),
      (L.presheaf.germ W y hyW).hom (L.presheaf.map (homOfLE hW).op m) =
        (L.presheaf.germ V y hyV).hom m := fun V W hW hyW hyV m =>
    TopCat.Presheaf.germ_res_apply L.presheaf (homOfLE hW) y hyW m
  have hadd : ∀ z₁ z₂, κ0 (z₁ + z₂) = κ0 z₁ + κ0 z₂ := by
    intro z₁ z₂
    obtain ⟨V₁, hV₁, hy₁, m₁, rfl⟩ := hrep z₁
    obtain ⟨V₂, hV₂, hy₂, m₂, rfl⟩ := hrep z₂
    have hyW : y ∈ V₁ ⊓ V₂ := ⟨hy₁, hy₂⟩
    have hW : V₁ ⊓ V₂ ≤ F.U.1 := inf_le_left.trans hV₁
    rw [← hres V₁ (V₁ ⊓ V₂) inf_le_left hyW hy₁ m₁, ← hres V₂ (V₁ ⊓ V₂) inf_le_right hyW hy₂ m₂,
      ← map_add, hκ0 _ hW hyW, hκ0 _ hW hyW, hκ0 _ hW hyW, map_add, map_add]
  have hsmul : ∀ (r : Y.presheaf.stalk y) z, κ0 (r • z) = r * κ0 z := by
    intro r z
    obtain ⟨V₁, hy₁, ρ, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf r
    obtain ⟨V₂, hV₂, hy₂, m, rfl⟩ := hrep z
    have hyW : y ∈ V₁ ⊓ V₂ := ⟨hy₁, hy₂⟩
    have hW : V₁ ⊓ V₂ ≤ F.U.1 := inf_le_right.trans hV₂
    have e1 : (Y.presheaf.germ V₁ y hy₁).hom ρ =
        (Y.presheaf.germ (V₁ ⊓ V₂) y hyW).hom (Y.presheaf.map (homOfLE inf_le_left).op ρ) :=
      (TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE inf_le_left) y hyW ρ).symm
    rw [e1, ← hres V₂ (V₁ ⊓ V₂) inf_le_right hyW hy₂ m, ← Stacks.ModuleStalk.germ_smul,
      hκ0 _ hW hyW, hκ0 _ hW hyW, map_smul, smul_eq_mul, map_mul]
  exact ⟨{ toFun := κ0, map_add' := hadd, map_smul' := hsmul }, hκ0⟩

end KLOS.Bertini.S16

end
